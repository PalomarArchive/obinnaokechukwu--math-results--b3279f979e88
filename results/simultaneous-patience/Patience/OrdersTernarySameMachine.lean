module
public import Patience.OrdersTernaryDifferenceMachine

/-! # Exhaustive physical Gates.same rail equality

Each actual pair of ternary symbols is compared using the existing rail
circuit. Both originals are restored, and a false accumulator does not
short-circuit the remaining pairs. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.TernarySameMachine

inductive Control where
  | left (acc : Bool) | right (acc : Bool) (x : K)
  | saveLeft (acc : Bool) (x y : K) | saveRight (acc : Bool) (y : K)
  | endRight (acc : Bool) | backLeft (acc : Bool) | putLeft (acc : Bool) (x : K)
  | backRight (acc : Bool) | putRight (acc : Bool) (y : K)
  | emit (acc : Bool) | done | invalid
deriving DecidableEq, Repr

private def controlCode : Control → Fin 12 × Bool × K × K
  | .left a => (0,a,0,0)
  | .right a x => (1,a,x,0)
  | .saveLeft a x y => (2,a,x,y)
  | .saveRight a y => (3,a,0,y)
  | .endRight a => (4,a,0,0)
  | .backLeft a => (5,a,0,0)
  | .putLeft a x => (6,a,x,0)
  | .backRight a => (7,a,0,0)
  | .putRight a y => (8,a,0,y)
  | .emit a => (9,a,0,0)
  | .done => (10,false,0,0)
  | .invalid => (11,false,0,0)

instance : Finite Control := Finite.of_injective controlCode
  (by intro a b h; cases a <;> cases b <;> simp_all [controlCode,Prod.ext_iff])

structure Config where
  pc : Control
  left : List K
  right : List K
  saveL : List K
  saveR : List K
  out : List Bool
deriving DecidableEq, Repr

def railEq (x y : K) : Bool := Gates.eval (Gates.wire x y) Gates.eq

def step (c : Config) : Config :=
  match c.pc with
  | .left a =>
    match c.left with
    | [] => {c with pc := .endRight a}
    | x::xs => {c with pc := .right a x, left := xs}
  | .right a x =>
    match c.right with
    | [] => {c with pc := .invalid}
    | y::ys => {c with pc := .saveLeft (a && railEq x y) x y, right := ys}
  | .saveLeft a x y => {c with pc := .saveRight a y, saveL := x::c.saveL}
  | .saveRight a y => {c with pc := .left a, saveR := y::c.saveR}
  | .endRight a =>
    match c.right with
    | [] => {c with pc := .backLeft a}
    | _::_ => {c with pc := .invalid}
  | .backLeft a =>
    match c.saveL with
    | [] => {c with pc := .emit a}
    | x::xs => {c with pc := .putLeft a x, saveL := xs}
  | .putLeft a x => {c with pc := .backRight a, left := x::c.left}
  | .backRight a =>
    match c.saveR with
    | [] => {c with pc := .invalid}
    | y::ys => {c with pc := .putRight a y, saveR := ys}
  | .putRight a y => {c with pc := .backLeft a, right := y::c.right}
  | .emit a => {c with pc := .done, out := a::c.out}
  | .done | .invalid => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (xs ys : List K) : Config := ⟨.left true,xs,ys,[],[],[]⟩

theorem collect (xs ys : List K) (h : xs.length=ys.length)
    (sx sy : List K) (out : List Bool) (a : Bool) :
    run (4*xs.length+2) ⟨.left a,xs,ys,sx,sy,out⟩ =
      ⟨.backLeft (a && (List.zipWith railEq xs ys).all id),[],[],
        xs.reverse++sx,ys.reverse++sy,out⟩ := by
  induction xs generalizing ys sx sy a with
  | nil =>
    cases ys with
    | nil => cases a <;> rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [List.length_cons,show 4*(xs.length+1)+2=4+(4*xs.length+2) by omega,run_add]
      change run (4*xs.length+2) ⟨.left (a && railEq x y),xs,ys,x::sx,y::sy,out⟩=_
      rw [ih ys h]
      simp [List.reverse_cons,List.append_assoc,Bool.and_assoc]

theorem restore (xs ys : List K) (h : xs.length=ys.length)
    (l r : List K) (out : List Bool) (a : Bool) :
    run (4*xs.length+2) ⟨.backLeft a,l,r,xs,ys,out⟩ =
      ⟨.done,xs.reverse++l,ys.reverse++r,[],[],a::out⟩ := by
  induction xs generalizing ys l r with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [List.length_cons,show 4*(xs.length+1)+2=4+(4*xs.length+2) by omega,run_add]
      change run (4*xs.length+2) ⟨.backLeft a,x::l,y::r,xs,ys,out⟩=_
      rw [ih ys h]
      simp [List.reverse_cons,List.append_assoc]

theorem equal_words (xs ys : List K) (h : xs.length=ys.length) :
    (List.zipWith railEq xs ys).all id=decide (xs=ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp [List.zipWith,ih ys h,railEq,Gates.eq_correct]

theorem encoded_same (xs ys : List K) (h : xs.length=ys.length) :
    run (8*xs.length+4) (start xs ys)=⟨.done,xs,ys,[],[],[decide (xs=ys)]⟩ := by
  have e := restore xs.reverse ys.reverse (by simpa using h) [] [] [] (decide (xs=ys))
  rw [show 8*xs.length+4=(4*xs.length+2)+(4*xs.length+2) by omega,run_add,start,
    collect xs ys h,equal_words xs ys h]
  simpa only [List.reverse_reverse,List.length_reverse,List.append_nil,Bool.true_and] using e

theorem same_input {a : ℕ} (u v : Word a) :
    run (8*a+4) (start (TernaryIterator.encode u) (TernaryIterator.encode v)) =
      ⟨.done,TernaryIterator.encode u,TernaryIterator.encode v,[],[],[(Gates.same u v).1]⟩ := by
  have e : TernaryIterator.encode u=TernaryIterator.encode v ↔ u=v :=
    (TernaryIterator.encode_injective a).eq_iff
  have h := encoded_same (TernaryIterator.encode u) (TernaryIterator.encode v) (by simp [TernaryIterator.encode_length])
  simpa only [TernaryIterator.encode_length,e, (Gates.same_spec u v).1] using h

end Patience.Orders.FieldSearch.TernarySameMachine
