module
public import Patience.OrdersSqrtTrialMachine

/-! # Actual storage rearm and onehot shift between source sqrt trials
The accepted flag names which root word survives. The other root and
the old trial square are physically popped, and the old onehot loses
one low bit and gains one high zero by actual bit movement. -/
@[expose] public section
namespace Patience.Orders.Query.SqrtRearmMachine

open Patience.Orders.Binary

abbrev Word := List Bool

inductive Phase
  | clearRoot | clearSquare | dropLow | scan | save (bit : Bool)
  | seedHigh | restore | put (bit : Bool) | done | invalid
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 10 × Bool
  | .clearRoot => (0,false)
  | .clearSquare => (1,false)
  | .dropLow => (2,false)
  | .scan => (3,false)
  | .save b => (4,b)
  | .seedHigh => (5,false)
  | .restore => (6,false)
  | .put b => (7,b)
  | .done => (8,false)
  | .invalid => (9,false)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  pc : Phase
  radicand : Word
  root : Word
  junk : Word
  square : Word
  hot : Word
  scratch : Word
  nextHot : Word
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .clearRoot =>
    match c.junk with
    | [] => {c with pc := .clearSquare}
    | _::xs => {c with junk := xs}
  | .clearSquare =>
    match c.square with
    | [] => {c with pc := .dropLow}
    | _::xs => {c with square := xs}
  | .dropLow =>
    match c.hot with
    | [] => {c with pc := .invalid}
    | _::xs => {c with pc := .scan, hot := xs}
  | .scan =>
    match c.hot with
    | [] => {c with pc := .seedHigh}
    | x::xs => {c with pc := .save x, hot := xs}
  | .save x => {c with pc := .scan, scratch := x::c.scratch}
  | .seedHigh => {c with pc := .restore,nextHot := false::c.nextHot}
  | .restore =>
    match c.scratch with
    | [] => {c with pc := .done}
    | x::xs => {c with pc := .put x,scratch := xs}
  | .put x => {c with pc := .restore,nextHot := x::c.nextHot}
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

def start (a r hot candidate square : Word) (accept : Bool) : Config :=
  if accept then ⟨.clearRoot,a,candidate,r,square,hot,[],[]⟩
  else ⟨.clearRoot,a,r,candidate,square,hot,[],[]⟩

theorem clear_root (c : Config) (xs : Word) :
    run (xs.length+1) {c with pc := .clearRoot,junk := xs}=
      {c with pc := .clearSquare,junk := []} := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem clear_square (c : Config) (xs : Word) :
    run (xs.length+1) {c with pc := .clearSquare,square := xs}=
      {c with pc := .dropLow,square := []} := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem scan (c : Config) (xs : Word) :
    run (2*xs.length+1) {c with pc := .scan,hot := xs}=
      {c with pc := .seedHigh, hot := [], scratch := xs.reverse++c.scratch} := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) {{c with scratch := x::c.scratch} with pc := .scan,hot := xs}=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem restore (c : Config) (xs : Word) :
    run (2*xs.length+1) {c with pc := .restore,scratch := xs}=
      {c with pc := .done, scratch := [],nextHot := xs.reverse++c.nextHot} := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) {{c with nextHot := x::c.nextHot} with pc := .restore,scratch := xs}=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem physical_shift (a r : Word) (x : Bool) (xs : Word) :
    run (4*(xs.length+1)) ⟨.dropLow,a,r,[],[],x::xs,[],[]⟩=
      ⟨.done,a,r,[],[],[],[],xs++[false]⟩ := by
  have h0 : run 1 ⟨.dropLow,a,r,[],[],x::xs,[],[]⟩=⟨.scan,a,r,[],[],xs,[],[]⟩ := rfl
  have h1 := scan ⟨.scan,a,r,[],[],xs,[],[]⟩ xs
  have h2 : run 1 ⟨.seedHigh,a,r,[],[],[],xs.reverse,[]⟩=⟨.restore,a,r,[],[],[],xs.reverse,[false]⟩ := rfl
  have h3 := restore ⟨.restore,a,r,[],[],[],xs.reverse,[false]⟩ xs.reverse
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h1 h3
  rw [show 4*(xs.length+1)=1+(2*xs.length+1)+1+(2*xs.length+1) by omega]
  exact join (join (join h0 h1) h2) h3

theorem input (w a r hot candidate square : ℕ) (hh : hot<2^(w+1)) (accept : Bool) :
    run (6*(w+1)+2)
      (start (bits (w+1) a) (bits (w+1) r) (bits (w+1) hot)
        (bits (w+1) candidate) (bits (w+1) square) accept)=
      ⟨.done,bits (w+1) a,bits (w+1) (if accept then candidate else r),[],[],[],[],
        bits (w+1) (hot/2)⟩ := by
  let ra := bits (w+1) a
  let rr := bits (w+1) (if accept then candidate else r)
  let junk := bits (w+1) (if accept then r else candidate)
  let ss := bits (w+1) square
  let hs := bits w (hot/2)
  let b := decide (hot%2=1)
  have e0 : start ra (bits (w+1) r) (bits (w+1) hot) (bits (w+1) candidate) ss accept=
    ⟨.clearRoot,ra,rr,junk,ss,b::hs,[],[]⟩ := by cases accept <;> rfl
  have e1 := clear_root ⟨.clearRoot,ra,rr,junk,ss,b::hs,[],[]⟩ junk
  have e2 := clear_square ⟨.clearSquare,ra,rr,[],ss,b::hs,[],[]⟩ ss
  have e3 := physical_shift ra rr b hs
  have hd : hot/2<2^w := by rw [pow_succ] at hh; omega
  simp only [junk,ss,hs,bits_length] at e1 e2 e3
  rw [show bits w (hot/2)++[false]=bits (w+1) (hot/2) from SpanPacketMachine.high_zeros hd 1] at e3
  rw [e0,show 6*(w+1)+2=(w+1+1)+(w+1+1)+4*(w+1) by omega]
  exact join (join e1 e2) e3

end Patience.Orders.Query.SqrtRearmMachine
