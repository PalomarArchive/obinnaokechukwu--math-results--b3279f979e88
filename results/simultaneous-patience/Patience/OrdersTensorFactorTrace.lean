module
public import Patience.OrdersTensorPreparedHeadFrame

/-! # Actual staged factor-retirement traces
The typed consecutive executions compose using a generic run law.
Their cost is the full actual entry occupancy plus fixed metadata
checks; no prior field-source bound is assumed here.
-/
@[expose] public section
namespace Patience.Orders.Query.TensorPreparedTrace

open Patience.Orders.FieldSearch

def Within (run : ℕ → C → C) (bound : ℕ) (src dst : C) : Prop :=
  ∃ k≤bound, run k src=dst

theorem within_join {run : ℕ → C → C} {a b c : C} {p q : ℕ}
    (add : ∀ n m x, run (n+m) x=run m (run n x))
    (one : Within run p a b) (two : Within run q b c) : Within run (p+q) a c := by
  obtain ⟨n,hn,h⟩ := one
  obtain ⟨m,hm,g⟩ := two
  exact ⟨n+m,Nat.add_le_add hn hm,(add n m a).trans ((congrArg (run m) h).trans g)⟩

theorem within_lift {A B : Type} {runA : ℕ → A → A} {runB : ℕ → B → B} (f : A → B)
    (lift : ∀ n a b, runA n a=b → Within runB n (f a) (f b))
    {a b : A} {n : ℕ} (h : Within runA n a b) : Within runB n (f a) (f b) := by
  obtain ⟨k,hk,e⟩ := h
  obtain ⟨j,hj,he⟩ := lift k a b e
  exact ⟨j,hj.trans hk,he⟩

namespace Field

theorem square_trace (c : FullFieldMachine.Config) :
    Within FullFieldOwnedDrainMachine.run (FullFieldOwnedDrainMachine.squareStages c)
      (FullFieldOwnedDrainMachine.start c) (FullFieldOwnedDrainMachine.modulusStart c) := by
  let run := FullFieldOwnedDrainMachine.run
  have a := within_join FullFieldOwnedDrainMachine.run_add (FullFieldOwnedDrainMachine.square_stage c) (FullFieldOwnedDrainMachine.multiple_stage c)
  have b := within_join FullFieldOwnedDrainMachine.run_add a (FullFieldOwnedDrainMachine.gate_local_stage c)
  have d := within_join FullFieldOwnedDrainMachine.run_add b (FullFieldOwnedDrainMachine.scan_local_stage c)
  have e := within_join FullFieldOwnedDrainMachine.run_add d (FullFieldOwnedDrainMachine.square_local_stage c)
  have h : Within run 1
      (FullFieldOwnedDrainMachine.placeSquare c ⟨.done,FieldSquareDrainMachine.cleaned c.sq⟩)
      (FullFieldOwnedDrainMachine.modulusStart c) :=
    ⟨1,le_rfl,FullFieldOwnedDrainMachine.square_to_modulus c⟩
  exact within_join FullFieldOwnedDrainMachine.run_add e h

theorem modulus_trace (c : FullFieldMachine.Config) :
    Within FullFieldOwnedDrainMachine.run (FullFieldOwnedDrainMachine.modulusStages c)
      (FullFieldOwnedDrainMachine.modulusStart c) (FullFieldOwnedDrainMachine.comparisonStart c) := by
  let run := FullFieldOwnedDrainMachine.run
  have a := within_join FullFieldOwnedDrainMachine.run_add (FullFieldOwnedDrainMachine.modulus_child_stage c) (FullFieldOwnedDrainMachine.modulus_scan_stage c)
  exact within_join FullFieldOwnedDrainMachine.run_add a (FullFieldOwnedDrainMachine.modulus_local_stage c)

theorem trace (c : FullFieldMachine.Config) :
    Within FullFieldOwnedDrainMachine.run (FullFieldOwnedDrainMachine.occupancy c+117)
      (FullFieldOwnedDrainMachine.start c) ⟨.done,FullFieldOwnedDrainMachine.cleaned c⟩ := by
  let run := FullFieldOwnedDrainMachine.run
  have a := within_join FullFieldOwnedDrainMachine.run_add (square_trace c) (modulus_trace c)
  rw [←FullFieldOwnedDrainMachine.full_field_stage_budget]
  exact within_join FullFieldOwnedDrainMachine.run_add a (FullFieldOwnedDrainMachine.comparison_stage c)

end Field

def retirementCost : FactorDispatchMachine.Config → ℕ
  | .fixed d c => FixedFactorRetireMachine.price d c
  | .paley c => PaleyAllOwnedDrainMachine.occupancy c+152
  | .pending .. => 0

theorem physical_retirement (c : FactorDispatchMachine.Config) (b : Bool)
    (h : FactorDispatchMachine.output c=[b]) :
    Within FactorRetireMachine.run (retirementCost c) (FactorRetireMachine.start c) (FactorRetireMachine.finished c) := by
  cases c with
  | pending tag deg xs ys => exact False.elim (FactorRetireMachine.answered_not_pending tag deg xs ys b h)
  | fixed d c => exact ⟨_,le_rfl,FactorRetireMachine.fixed_retired d c⟩
  | paley c =>
    let run := FactorRetireMachine.run
    have hf : Within run (FullFieldOwnedDrainMachine.occupancy c.field+117)
        (.paley (PaleyAllOwnedDrainMachine.placeField c (FullFieldOwnedDrainMachine.start c.field)))
        (.paley (PaleyAllOwnedDrainMachine.placeField c ⟨.done,FullFieldOwnedDrainMachine.cleaned c.field⟩)) :=
      within_lift (runA := FullFieldOwnedDrainMachine.run) (runB := FactorRetireMachine.run)
        (fun q => FactorRetireMachine.Config.paley (PaleyAllOwnedDrainMachine.placeField c q))
        (fun n a b e => FactorRetireMachine.paley_field_stage n c a b e) (Field.trace c.field)
    have ht : Within run 1
        (.paley (PaleyAllOwnedDrainMachine.placeField c ⟨.done,FullFieldOwnedDrainMachine.cleaned c.field⟩))
        (.paley (PaleyAllOwnedDrainMachine.placeOuter (PaleyOuterDrainMachine.start
          (PaleyAllOwnedDrainMachine.fieldCleaned c)))) :=
      ⟨1,le_rfl,FactorRetireMachine.paley_handoff c⟩
    have ho := FactorRetireMachine.paley_outer_stage c
    have e := within_join FactorRetireMachine.run_add (within_join FactorRetireMachine.run_add hf ht) ho
    have costs : (FullFieldOwnedDrainMachine.occupancy c.field+117)+1+
        (PaleyOuterDrainMachine.actualOuterOccupancy c+34)=retirementCost (.paley c) := by
      change (FullFieldOwnedDrainMachine.occupancy c.field+117)+1+
        (PaleyOuterDrainMachine.actualOuterOccupancy c+34)=
        FullFieldOwnedDrainMachine.occupancy c.field+PaleyOuterDrainMachine.actualOuterOccupancy c+152
      omega
    rw [costs] at e
    exact e

end Patience.Orders.Query.TensorPreparedTrace
