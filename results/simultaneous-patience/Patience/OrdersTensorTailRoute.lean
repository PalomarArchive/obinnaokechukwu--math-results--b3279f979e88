module
public import Patience.OrdersTensorRemainderPairCorrect

/-! # Physically move a normalized binary tail into the next raw address
The old raw word is popped first. The normalized little-endian
remainder is reversed onto a temporary stack, then reversed into the
real raw-address bank, without dropping or creating any operand bit.
-/
@[expose] public section
namespace Patience.Orders.Query.TensorTailRouteMachine

inductive Phase where
  | clear | take | save (b : Bool) | restore | put (b : Bool) | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 6 × Bool
  | .clear => (0,false) | .take => (1,false) | .save b => (2,b)
  | .restore => (3,false) | .put b => (4,b) | .done => (5,false)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  pc : Phase
  raw : List Bool
  rem : List Bool
  work : List Bool
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .clear =>
    match c.raw with
    | [] => {c with pc := .take}
    | _::xs => {c with raw := xs}
  | .take =>
    match c.rem with
    | [] => {c with pc := .restore}
    | x::xs => {c with pc := .save x,rem := xs}
  | .save b => {c with pc := .take,work := b::c.work}
  | .restore =>
    match c.work with
    | [] => {c with pc := .done}
    | x::xs => {c with pc := .put x,work := xs}
  | .put b => {c with pc := .restore,raw := b::c.raw}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

theorem clear_raw (xs ys ts : List Bool) :
    run (xs.length+1) ⟨.clear,xs,ys,ts⟩=⟨.take,[],ys,ts⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons]
    change run (xs.length+1) ⟨.clear,xs,ys,ts⟩=_
    exact ih

theorem take_reverse (xs ys ts : List Bool) :
    run (2*ys.length+1) ⟨.take,xs,ys,ts⟩=⟨.restore,xs,[],ys.reverse++ts⟩ := by
  induction ys generalizing ts with
  | nil => rfl
  | cons y ys ih =>
    rw [List.length_cons,show 2*(ys.length+1)+1=2+(2*ys.length+1) by omega,run_add]
    change run (2*ys.length+1) ⟨.take,xs,ys,y::ts⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem restore_raw (xs ys ts : List Bool) :
    run (2*ts.length+1) ⟨.restore,xs,ys,ts⟩=⟨.done,ts.reverse++xs,ys,[]⟩ := by
  induction ts generalizing xs with
  | nil => rfl
  | cons t ts ih =>
    rw [List.length_cons,show 2*(ts.length+1)+1=2+(2*ts.length+1) by omega,run_add]
    change run (2*ts.length+1) ⟨.restore,t::xs,ys,ts⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

def price (xs ys : List Bool) : ℕ := xs.length+4*ys.length+3

theorem route_input (xs ys : List Bool) :
    run (price xs ys) ⟨.clear,xs,ys,[]⟩=⟨.done,ys,[],[]⟩ := by
  have h1 := clear_raw xs ys []
  have h2 := take_reverse [] ys []
  have h3 := restore_raw [] [] ys.reverse
  rw [List.append_nil] at h2
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at h3
  rw [show price xs ys=(xs.length+1)+(2*ys.length+1)+(2*ys.length+1) by unfold price; omega,
    run_add ((xs.length+1)+(2*ys.length+1)) (2*ys.length+1),
    run_add (xs.length+1) (2*ys.length+1),h1,h2,h3]

end Patience.Orders.Query.TensorTailRouteMachine
