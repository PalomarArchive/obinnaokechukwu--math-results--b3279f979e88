module
public import Patience.OrdersRawSqrtMachine

/-! # Actual width changes around the existing cap square root
The widening pass writes fixed high zeros and a width countdown tape.
The narrowing pass spends that tape to retain the low word, then
physically drains the widened high bits. -/
@[expose] public section
namespace Patience.Orders.Query.CapWidthMachine

open Patience.Orders.Binary

abbrev Word := List Bool

inductive Phase
  | scan | save (b : Bool) | count
  | pad (left : Fin 4) | padCount (left : Fin 4)
  | restore | put (b : Bool) | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 8 × Bool × Fin 4
  | .scan => (0,false,0)
  | .save b => (1,b,0)
  | .count => (2,false,0)
  | .pad k => (3,false,k)
  | .padCount k => (4,false,k)
  | .restore => (5,false,0)
  | .put b => (6,b,0)
  | .done => (7,false,0)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  pc : Phase
  bump : Fin 4
  source : Word
  scratch : Word
  out : Word
  count : List Unit
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .scan =>
    match c.source with
    | [] => {c with pc := .pad c.bump}
    | x::xs => {c with pc := .save x, source := xs}
  | .save x => {c with pc := .count,scratch := x::c.scratch}
  | .count => {c with pc := .scan,count := ()::c.count}
  | .pad k =>
    if k.val=0 then {c with pc := .restore}
    else {c with pc := .padCount ⟨k.val-1,by omega⟩,out := false::c.out}
  | .padCount k => {c with pc := .pad k,count := ()::c.count}
  | .restore =>
    match c.scratch with
    | [] => {c with pc := .done}
    | x::xs => {c with pc := .put x,scratch := xs}
  | .put x => {c with pc := .restore,out := x::c.out}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

theorem join {n k : ℕ} {c d e : Config} (h : run n c=d) (g : run k d=e) :
    run (n+k) c=e := by rw [run_add,h,g]

def start (bump : Fin 4) (xs : Word) : Config := ⟨.scan,bump,xs,[],[],[]⟩

theorem scan (xs l out : Word) (ws : List Unit) (p : Fin 4) :
    run (3*xs.length+1) ⟨.scan,p,xs,l,out,ws⟩=
      ⟨.pad p,p,[],xs.reverse++l,out,List.replicate xs.length ()++ws⟩ := by
  induction xs generalizing l ws with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,run_add]
    change run (3*xs.length+1) ⟨.scan,p,xs,x::l,out,()::ws⟩=_
    rw [ih]
    simp only [List.reverse_cons,List.replicate_succ',List.append_assoc,List.singleton_append]

theorem pad (k : Fin 4) (c : Config) :
    run (2*k.val+1) {c with pc := .pad k}=
      { c with
        pc := .restore
        out := List.replicate k.val false++c.out
        count := List.replicate k.val ()++c.count } := by
  fin_cases k <;> rfl

theorem restore (c : Config) (xs : Word) :
    run (2*xs.length+1) {c with pc := .restore,scratch := xs}=
      {c with pc := .done,scratch := [],out := xs.reverse++c.out} := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) {{c with out := x::c.out} with pc := .restore,scratch := xs}=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

def price (k : Fin 4) (ell : ℕ) := 5*ell+2*k.val+3

theorem input (k : Fin 4) (xs : Word) :
    run (price k xs.length) (start k xs)=
      ⟨.done,k,[],[],xs++List.replicate k.val false,List.replicate (xs.length+k.val) ()⟩ := by
  have hs := scan xs [] [] [] k
  simp only [List.append_nil] at hs
  have hp := pad k ⟨.pad k,k,[],xs.reverse,[],List.replicate xs.length ()⟩
  have hr := restore ⟨.restore,k,[],xs.reverse,List.replicate k.val false,
    List.replicate k.val ()++List.replicate xs.length ()⟩ xs.reverse
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse,←List.replicate_add] at hp hr
  rw [show price k xs.length=3*xs.length+1+(2*k.val+1)+(2*xs.length+1) by unfold price; omega]
  simpa only [start,Nat.add_comm k.val xs.length] using (join (join hs hp) hr)

theorem widens (k : Fin 4) {ell a : ℕ} (h : a<2^ell) :
    run (price k ell) (start k (bits ell a))=
      ⟨.done,k,[],[],bits (ell+k.val) a,List.replicate (ell+k.val) ()⟩ := by
  simpa only [bits_length,SpanPacketMachine.high_zeros h] using input k (bits ell a)

end Patience.Orders.Query.CapWidthMachine

namespace Patience.Orders.Query.CapNarrowMachine

open Patience.Orders.Binary

abbrev Word := List Bool

inductive Phase
  | read | take | save (b : Bool) | discardHigh | restore | put (b : Bool) | done | invalid
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 8 × Bool
  | .read => (0,false)
  | .take => (1,false)
  | .save b => (2,b)
  | .discardHigh => (3,false)
  | .restore => (4,false)
  | .put b => (5,b)
  | .done => (6,false)
  | .invalid => (7,false)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  pc : Phase
  limit : List Unit
  source : Word
  scratch : Word
  out : Word
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .read =>
    match c.limit with
    | [] => {c with pc := .discardHigh}
    | _::ls => {c with pc := .take,limit := ls}
  | .take =>
    match c.source with
    | [] => {c with pc := .invalid}
    | x::xs => {c with pc := .save x,source := xs}
  | .save x => {c with pc := .read,scratch := x::c.scratch}
  | .discardHigh =>
    match c.source with
    | [] => {c with pc := .restore}
    | _::xs => {c with source := xs}
  | .restore =>
    match c.scratch with
    | [] => {c with pc := .done}
    | x::xs => {c with pc := .put x,scratch := xs}
  | .put x => {c with pc := .restore,out := x::c.out}
  | .done | .invalid => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

theorem join {n k : ℕ} {c d e : Config} (h : run n c=d) (g : run k d=e) :
    run (n+k) c=e := by rw [run_add,h,g]

def start (count : List Unit) (xs : Word) : Config := ⟨.read,count,xs,[],[]⟩

theorem scan (xs high scratch out : Word) :
    run (3*xs.length+1) ⟨.read,List.replicate xs.length (),xs++high,scratch,out⟩=
      ⟨.discardHigh,[],high,xs.reverse++scratch,out⟩ := by
  induction xs generalizing scratch with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,run_add]
    change run (3*xs.length+1) ⟨.read,List.replicate xs.length (),xs++high,x::scratch,out⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem discard (xs scratch out : Word) :
    run (xs.length+1) ⟨.discardHigh,[],xs,scratch,out⟩=
      ⟨.restore,[],[],scratch,out⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem restore (xs out : Word) :
    run (2*xs.length+1) ⟨.restore,[],[],xs,out⟩=
      ⟨.done,[],[],[],xs.reverse++out⟩ := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) ⟨.restore,[],[],xs,x::out⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

def price (lo high : ℕ) := 5*lo+high+3

theorem input (xs high : Word) :
    run (price xs.length high.length) (start (List.replicate xs.length ()) (xs++high))=
      ⟨.done,[],[],[],xs⟩ := by
  have hs := scan xs high [] []
  have hd := discard high xs.reverse []
  have hr := restore xs.reverse []
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at hs hr
  rw [show price xs.length high.length=3*xs.length+1+(high.length+1)+(2*xs.length+1) by unfold price; omega]
  exact join (join hs hd) hr

theorem narrows {w a : ℕ} (h : a<2^w) :
    run (6*w+4) (start (List.replicate w ()) (bits (sqrtWidth w) a))=
      ⟨.done,[],[],[],bits w a⟩ := by
  have e := input (bits w a) (List.replicate (w+1) false)
  simp only [bits_length,List.length_replicate,SpanPacketMachine.high_zeros h] at e
  have hw : w+(w+1)=sqrtWidth w := by unfold sqrtWidth; omega
  have ht : price w (w+1)=6*w+4 := by unfold price; omega
  simpa only [hw,ht] using e

end Patience.Orders.Query.CapNarrowMachine
