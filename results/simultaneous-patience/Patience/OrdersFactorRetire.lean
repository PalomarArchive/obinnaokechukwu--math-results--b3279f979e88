module
public import Patience.OrdersPaleyAllOwnedEmpty
public import Patience.OrdersFixedFactorRetire
public import Patience.OrdersPaleyAllOwnedEmpty

/-! # Retire the actual completed factor branch without erasing live data
A finite choice delegates the fixed or Paley drain in the same existing
branch banks. The pending constructor is not a completed factor and is
left untouched. The packed retired data state remains present.
-/
@[expose] public section
namespace Patience.Orders.Query.FactorRetireMachine

inductive Config where
  | pending (tag : FactorDispatchMachine.Tag) (d : List Unit) (x y : List Bool)
  | fixed (body : FixedFactorRetireMachine.Config)
  | paley (body : PaleyAllOwnedDrainMachine.Config)
deriving DecidableEq, Repr

abbrev Control := FactorDispatchMachine.Tag ⊕ (FixedFactorRetireMachine.Control ⊕ PaleyAllOwnedDrainMachine.Control)

def control : Config → Control
  | .pending t _ _ _ => .inl t
  | .fixed c => .inr (.inl (FixedFactorRetireMachine.control c))
  | .paley c => .inr (.inr (PaleyAllOwnedDrainMachine.control c))

def start : FactorDispatchMachine.Config → Config
  | .pending t d x y => .pending t d x y
  | .fixed d c => .fixed (FixedFactorRetireMachine.start d c)
  | .paley c => .paley (PaleyAllOwnedDrainMachine.start c)

def step : Config → Config
  | .fixed c => .fixed (FixedFactorRetireMachine.step c)
  | .paley c => .paley (PaleyAllOwnedDrainMachine.step c)
  | c => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

theorem lift_fixed (n : ℕ) (c : FixedFactorRetireMachine.Config) :
    run n (.fixed c)=.fixed (FixedFactorRetireMachine.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

theorem lift_paley (n : ℕ) (c : PaleyAllOwnedDrainMachine.Config) :
    run n (.paley c)=.paley (PaleyAllOwnedDrainMachine.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

def finished : FactorDispatchMachine.Config → Config
  | .fixed _ c => .fixed ⟨.done,[],FixedFactorRetireMachine.cleaned c⟩
  | .paley c => .paley ⟨.done,PaleyAllOwnedDrainMachine.cleaned c⟩
  | .pending t d x y => .pending t d x y

def empty : Config → Prop
  | .fixed c => c.phase=.done ∧ c.degree=[] ∧ c.body.left=[] ∧ c.body.right=[] ∧ c.body.out=[]
  | .paley c => c.phase=.done ∧ PaleyAllOwnedDrainMachine.occupancy c.body=0
  | .pending .. => False

theorem answered_not_pending (tag : FactorDispatchMachine.Tag) (d : List Unit) (x y : List Bool) (b : Bool) :
    FactorDispatchMachine.output (.pending tag d x y)≠[b] := by simp [FactorDispatchMachine.output]

theorem finished_empty (c : FactorDispatchMachine.Config) (b : Bool) (h : FactorDispatchMachine.output c=[b]) :
    empty (finished c) := by
  cases c with
  | pending t d x y => exact False.elim (answered_not_pending t d x y b h)
  | fixed d c => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | paley c => exact ⟨rfl,PaleyAllOwnedDrainMachine.all_owned_empty c⟩

theorem fixed_retired (d : List Unit) (c : FixedFactorMachine.Config) :
    run (FixedFactorRetireMachine.price d c) (start (.fixed d c))=finished (.fixed d c) := by
  change run _ (.fixed (FixedFactorRetireMachine.start d c))=_
  rw [lift_fixed,FixedFactorRetireMachine.retire]
  rfl

theorem paley_field_stage (n : ℕ) (c : DecodedPaleyQueryMachine.Config)
    (a b : FullFieldOwnedDrainMachine.Config) (h : FullFieldOwnedDrainMachine.run n a=b) :
    ∃ k≤n, run k (.paley (PaleyAllOwnedDrainMachine.placeField c a))=
      .paley (PaleyAllOwnedDrainMachine.placeField c b) := by
  obtain ⟨k,hk,he⟩ := PaleyAllOwnedDrainMachine.lift_field n c a b h
  exact ⟨k,hk,by rw [lift_paley,he]⟩

theorem paley_handoff (c : DecodedPaleyQueryMachine.Config) :
    run 1 (.paley (PaleyAllOwnedDrainMachine.placeField c ⟨.done,FullFieldOwnedDrainMachine.cleaned c.field⟩))=
      .paley (PaleyAllOwnedDrainMachine.placeOuter (PaleyOuterDrainMachine.start
        (PaleyAllOwnedDrainMachine.fieldCleaned c))) := by
  rw [lift_paley,PaleyAllOwnedDrainMachine.field_to_outer]

theorem paley_outer_stage (c : DecodedPaleyQueryMachine.Config) :
    ∃ k≤PaleyOuterDrainMachine.actualOuterOccupancy c+34,
      run k (.paley (PaleyAllOwnedDrainMachine.placeOuter (PaleyOuterDrainMachine.start
        (PaleyAllOwnedDrainMachine.fieldCleaned c))))=finished (.paley c) := by
  obtain ⟨k,hk,he⟩ := PaleyAllOwnedDrainMachine.outer_stage c
  exact ⟨k,hk,by rw [lift_paley,he]; rfl⟩

end Patience.Orders.Query.FactorRetireMachine
