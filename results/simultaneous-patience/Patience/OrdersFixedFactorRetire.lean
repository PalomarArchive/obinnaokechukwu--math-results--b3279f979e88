module
public import Patience.OrdersFactorDispatchMachine

/-! # Physical retirement of the actual fixed-factor branch
All four active stacks (retained degree, two address slots and result)
are popped explicitly. This is the complementary fixed-table branch
to the physically drained Paley field.
-/
@[expose] public section
namespace Patience.Orders.Query.FixedFactorRetireMachine

inductive Phase where | degree | left | right | output | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 5
  | .degree => 0 | .left => 1 | .right => 2 | .output => 3 | .done => 4

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode])

structure Config where
  phase : Phase
  degree : List Unit
  body : FixedFactorMachine.Config
deriving DecidableEq, Repr

abbrev Control := Phase × FixedFactorMachine.Control

def control (c : Config) : Control := ⟨c.phase,FixedFactorMachine.control c.body⟩

def step (c : Config) : Config :=
  match c.phase with
  | .degree =>
    match c.degree with
    | [] => {c with phase := .left}
    | _::ds => {c with degree := ds}
  | .left =>
    match c.body.left with
    | [] => {c with phase := .right}
    | _::xs => {c with body := {c.body with left := xs}}
  | .right =>
    match c.body.right with
    | [] => {c with phase := .output}
    | _::ys => {c with body := {c.body with right := ys}}
  | .output =>
    match c.body.out with
    | [] => {c with phase := .done}
    | _::bs => {c with body := {c.body with out := bs}}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (d : List Unit) (c : FixedFactorMachine.Config) : Config := ⟨.degree,d,c⟩

def cleaned (c : FixedFactorMachine.Config) : FixedFactorMachine.Config :=
  {c with left := [],right := [],out := []}

def price (d : List Unit) (c : FixedFactorMachine.Config) : ℕ :=
  d.length+c.left.length+c.right.length+c.out.length+4

theorem pop_degree (d : List Unit) (c : FixedFactorMachine.Config) :
    run (d.length+1) ⟨.degree,d,c⟩=⟨.left,[],c⟩ := by
  induction d with
  | nil => rfl
  | cons x ds ih =>
    rw [List.length_cons]
    change run (ds.length+1) ⟨.degree,ds,c⟩=_
    exact ih

theorem pop_left (xs : List Bool) (c : FixedFactorMachine.Config) :
    run (xs.length+1) ⟨.left,[],{c with left := xs}⟩=⟨.right,[],{c with left := []}⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons]
    change run (xs.length+1) ⟨.left,[],{c with left := xs}⟩=_
    exact ih

theorem pop_right (ys : List Bool) (c : FixedFactorMachine.Config) :
    run (ys.length+1) ⟨.right,[],{c with right := ys}⟩=⟨.output,[],{c with right := []}⟩ := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.length_cons]
    change run (ys.length+1) ⟨.right,[],{c with right := ys}⟩=_
    exact ih

theorem pop_output (bs : List Bool) (c : FixedFactorMachine.Config) :
    run (bs.length+1) ⟨.output,[],{c with out := bs}⟩=⟨.done,[],{c with out := []}⟩ := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons]
    change run (bs.length+1) ⟨.output,[],{c with out := bs}⟩=_
    exact ih

/-- On the actual fixed-factor state, physical retirement visits every
owned stack, leaves the old finite tag/control, and charges entry
symbol count plus four empty-bank observations. -/
theorem retire (d : List Unit) (c : FixedFactorMachine.Config) :
    run (price d c) (start d c)=⟨.done,[],cleaned c⟩ := by
  have a := pop_degree d c
  have b := pop_left c.left c
  have e := pop_right c.right {c with left := []}
  have f := pop_output c.out {c with left := [],right := []}
  have h1 : {c with left := c.left}=c := by cases c; rfl
  have h2 : { {c with left := []} with right := c.right}={c with left := []} := by cases c; rfl
  have h3 : { {c with left := [],right := []} with out := c.out}={c with left := [],right := []} := by cases c; rfl
  rw [h1] at b
  rw [h2] at e
  rw [h3] at f
  rw [show price d c=(d.length+1)+(c.left.length+1)+(c.right.length+1)+(c.out.length+1) by unfold price; omega,
    run_add ((d.length+1)+(c.left.length+1)+(c.right.length+1)) (c.out.length+1),
    run_add ((d.length+1)+(c.left.length+1)) (c.right.length+1),run_add (d.length+1) (c.left.length+1)]
  change run (c.out.length+1) (run (c.right.length+1) (run (c.left.length+1)
    (run (d.length+1) ⟨.degree,d,c⟩)))=_
  rw [a,b,e,f]
  rfl

theorem retired_gate_shape (c : FixedFactorMachine.Config) :
    (cleaned c).left=[] ∧ (cleaned c).right=[] ∧ (cleaned c).out=[] ∧
      (cleaned c).tag=c.tag ∧ (cleaned c).pc=c.pc :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Patience.Orders.Query.FixedFactorRetireMachine
