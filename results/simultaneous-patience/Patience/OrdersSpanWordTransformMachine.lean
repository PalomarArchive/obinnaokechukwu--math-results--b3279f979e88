module
public import Patience.OrdersRectangleFrontMachine

/-! # Width-preserving physical zero masking and fixed literal generation
The bit-stack scan reads and restores the actual operand. In masking
mode it returns either its bits or a same-width zero bank. In literal
mode a finite register (at most five bits) emits the low digits of a
constant bit by bit, with zeros after the finite value is consumed.
-/
@[expose] public section
namespace Patience.Orders.Query.SpanWordTransformMachine

open Patience.Orders.Binary

inductive Mode
  | mask (keep : Bool) | literal (v : Fin 32)
deriving DecidableEq, Repr

private def modeCode : Mode → Bool ⊕ Fin 32
  | .mask b => .inl b
  | .literal x => .inr x

instance : Finite Mode := Finite.of_injective modeCode
  (by intro x y h; cases x <;> cases y <;> simp_all [modeCode])

def digit (m : Mode) (x : Bool) : Bool :=
  match m with
  | .mask b => b && x
  | .literal v => decide (v.val%2=1)

def next : Mode → Mode
  | .mask b => .mask b
  | .literal v => .literal ⟨v.val/2,by omega⟩

def word : Mode → List Bool → List Bool
  | _,[] => []
  | m,x::xs => digit m x::word (next m) xs

theorem word_literal (v : Fin 32) (xs : List Bool) :
    word (.literal v) xs=bits xs.length v.val := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih => simp only [word,digit,next,List.length_cons,bits,ih]

theorem word_mask_true (xs : List Bool) : word (.mask true) xs=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [word,digit,next,Bool.true_and,ih]

theorem word_mask_false (xs : List Bool) : word (.mask false) xs=List.replicate xs.length false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [word,digit,next,Bool.false_and,ih,List.length_cons,List.replicate_succ]

inductive Phase
  | take (mode : Mode) | save (mode : Mode) (bit : Bool) | write (mode : Mode) (bit : Bool)
  | restore | put (bit : Bool) | reverse | output (bit : Bool) | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 8 × Option Mode × Bool
  | .take m => (0,some m,false)
  | .save m x => (1,some m,x)
  | .write m x => (2,some m,x)
  | .restore => (3,none,false)
  | .put x => (4,none,x)
  | .reverse => (5,none,false)
  | .output x => (6,none,x)
  | .done => (7,none,false)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  pc : Phase
  src : List Bool
  save : List Bool
  rev : List Bool
  out : List Bool
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .take m =>
    match c.src with
    | [] => {c with pc := .restore}
    | x::xs => {c with pc := .save m x,src := xs}
  | .save m x => {c with pc := .write m x,save := x::c.save}
  | .write m x => {c with pc := .take (next m),rev := digit m x::c.rev}
  | .restore =>
    match c.save with
    | [] => {c with pc := .reverse}
    | x::xs => {c with pc := .put x, save := xs}
  | .put x => {c with pc := .restore,src := x::c.src}
  | .reverse =>
    match c.rev with
    | [] => {c with pc := .done}
    | x::xs => {c with pc := .output x,rev := xs}
  | .output x => {c with pc := .reverse,out := x::c.out}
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

def start (m : Mode) (xs : List Bool) : Config := ⟨.take m,xs,[],[],[]⟩

theorem scan (m : Mode) (xs ss rs out : List Bool) :
    run (3*xs.length+1) ⟨.take m,xs,ss,rs,out⟩=
      ⟨.restore,[],xs.reverse++ss,(word m xs).reverse++rs,out⟩ := by
  induction xs generalizing m ss rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,run_add]
    change run (3*xs.length+1) ⟨.take (next m),xs,x::ss,digit m x::rs,out⟩=_
    rw [ih]
    simp only [word,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem restore (xs ss rs out : List Bool) :
    run (2*ss.length+1) ⟨.restore,xs,ss,rs,out⟩=
      ⟨.reverse,ss.reverse++xs,[],rs,out⟩ := by
  induction ss generalizing xs with
  | nil => rfl
  | cons s ss ih =>
    rw [List.length_cons,show 2*(ss.length+1)+1=2+(2*ss.length+1) by omega,run_add]
    change run (2*ss.length+1) ⟨.restore,s::xs,ss,rs,out⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem reverse (xs ss rs out : List Bool) :
    run (2*rs.length+1) ⟨.reverse,xs,ss,rs,out⟩=
      ⟨.done,xs,ss,[],rs.reverse++out⟩ := by
  induction rs generalizing out with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons,show 2*(rs.length+1)+1=2+(2*rs.length+1) by omega,run_add]
    change run (2*rs.length+1) ⟨.reverse,xs,ss,rs,r::out⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem word_length (m : Mode) (xs : List Bool) : (word m xs).length=xs.length := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => simp only [word,List.length_cons,ih]

def price (w : ℕ) := 7*w+3

theorem input (m : Mode) (xs : List Bool) :
    run (price xs.length) (start m xs)=⟨.done,xs,[],[],word m xs⟩ := by
  have h := scan m xs [] [] []
  have g := restore [] xs.reverse (word m xs).reverse []
  have e := reverse xs [] (word m xs).reverse []
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse,word_length] at h g e
  have ht : price xs.length=3*xs.length+1+(2*xs.length+1)+(2*xs.length+1) := by unfold price; omega
  rw [ht]
  exact join (join h g) e

theorem literal_input (v : Fin 32) (xs : List Bool) :
    run (price xs.length) (start (.literal v) xs)=⟨.done,xs,[],[],bits xs.length v.val⟩ := by
  rw [input,word_literal]

theorem mask_input (b : Bool) (xs : List Bool) :
    run (price xs.length) (start (.mask b) xs)=
      ⟨.done,xs,[],[],if b then xs else List.replicate xs.length false⟩ := by
  cases b <;> simp only [input,word_mask_true,word_mask_false,ite_true,ite_false,
    Bool.false_eq_true]

end Patience.Orders.Query.SpanWordTransformMachine
