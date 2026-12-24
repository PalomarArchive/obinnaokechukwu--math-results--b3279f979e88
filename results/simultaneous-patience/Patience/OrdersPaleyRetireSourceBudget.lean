module
public import Patience.OrdersFieldModulusOccupancy
public import Patience.OrdersFieldSquareOccupancy
public import Patience.OrdersPaleyAllOwnedEmpty
public import Patience.OrdersPaleyOuterOccupancy

/-! # The actual Paley query pays for its full finite-bank retirement

The two field selectors' owned scratch excludes the physically borrowed
inputs. The selected modulus itself is owned by the modulus selector,
so the square-stage projection must account for writes to it.
-/
@[expose] public section
namespace Patience.Orders.Query.FullFieldOwnedDrainMachine

open Patience.Orders.FieldSearch

theorem root_modulus_step (c : RootGateMachine.Config) :
    (RootGateMachine.step c).multiple.u.source.length≤c.multiple.u.source.length+1 := by
  have h := FieldSquareDrainMachine.product_u_source_step (RootGateMachine.convView false c)
  generalize hp : c.phase=p
  cases p with
  | convolution side =>
    cases side <;> simp only [RootGateMachine.step,hp]
    all_goals split
    all_goals simp_all [RootGateMachine.convView,RootGateMachine.convWrite]
  | _ =>
    simp only [RootGateMachine.step,hp]
    try split
    all_goals simp_all [RootGateMachine.lookupWrite]

theorem root_scan_modulus_step (c : RootScanMachine.Config) :
    (RootScanMachine.step c).gate.multiple.u.source.length≤c.gate.multiple.u.source.length+1 := by
  have h := root_modulus_step (RootScanMachine.gateView c)
  generalize hp : c.phase=p
  cases p with
  | drain r =>
    cases r <;> simp only [RootScanMachine.step,hp,RootScanMachine.residual]
    all_goals split
    all_goals simp_all [RootScanMachine.setResidual]
  | _ =>
    simp only [RootScanMachine.step,hp]
    try split
    try split
    all_goals simp_all [RootScanMachine.gateView,RootScanMachine.gateWrite,RootScanMachine.restart,
      ProductScanMachine.restart]

theorem witness_modulus_step (c : SquareWitnessSelector.Config) :
    (SquareWitnessSelector.step c).scan.gate.multiple.u.source.length≤c.scan.gate.multiple.u.source.length+1 := by
  have h := root_scan_modulus_step c.scan
  generalize hp : c.phase=p
  cases p <;> simp only [SquareWitnessSelector.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp_all [SquareWitnessSelector.setY,SquareWitnessSelector.setCandidate,
    SquareWitnessSelector.iterWrite,SquareWitnessSelector.restart]

theorem square_modulus_step (c : SquareOuterMachine.Config) :
    (SquareOuterMachine.modulus (SquareOuterMachine.step c)).length ≤
      (SquareOuterMachine.modulus c).length+1 := by
  have h := witness_modulus_step c.inner
  generalize hp : c.phase=p
  cases p <;> simp only [SquareOuterMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals try have he := congrArg List.length (by assumption : SquareOuterMachine.modulus c = _)
  all_goals simp_all [SquareOuterMachine.modulus,SquareOuterMachine.setCandidate,SquareOuterMachine.setModulus,
    SquareOuterMachine.setWitness,SquareOuterMachine.iterWrite,SquareOuterMachine.restart,
    SquareWitnessSelector.setY,SquareWitnessSelector.setCandidate,SquareWitnessSelector.restart]
  omega

theorem square_x_occupancy (c : SquareOuterMachine.Config) (xs : List K) :
    FieldSquareDrainMachine.occupancy (FullFieldMachine.setSquareX c xs)=
      FieldSquareDrainMachine.occupancy c := rfl

theorem square_view_occupancy (c : FullFieldMachine.Config) :
    FieldSquareDrainMachine.occupancy (FullFieldMachine.squareView c)=
      FieldSquareDrainMachine.occupancy c.sq := by
  rw [FullFieldMachine.squareView,square_x_occupancy,FieldSquareDrainMachine.outer_modulus_occupancy]

theorem square_write_occupancy (c : FullFieldMachine.Config) (q : SquareOuterMachine.Config) :
    FieldSquareDrainMachine.occupancy (FullFieldMachine.squareWrite c q).sq=
      FieldSquareDrainMachine.occupancy q := by
  rw [FullFieldMachine.squareWrite,square_x_occupancy,FieldSquareDrainMachine.outer_modulus_occupancy]

theorem modulus_candidate_occ (c : CountedModulusMachine.Config) (xs : List K) :
    FieldModulusDrainMachine.occupancy (CountedModulusMachine.setCandidate c xs)+
        (CountedModulusMachine.candidate c).length=
      FieldModulusDrainMachine.occupancy c+xs.length := by
  have h := FieldModulusDrainMachine.degree_set_word c.scan xs
  simp only [FieldModulusDrainMachine.occ_split,CountedModulusMachine.setCandidate,
    CountedModulusMachine.candidate]
  omega

theorem modulus_square_view (c : FullFieldMachine.Config) :
    SquareOuterMachine.modulus (FullFieldMachine.squareView c)=
      CountedModulusMachine.candidate c.mdl := rfl

theorem modulus_square_write (c : FullFieldMachine.Config) (q : SquareOuterMachine.Config) :
    FieldModulusDrainMachine.occupancy (FullFieldMachine.squareWrite c q).mdl+
        (CountedModulusMachine.candidate c.mdl).length=
      FieldModulusDrainMachine.occupancy c.mdl+(SquareOuterMachine.modulus q).length :=
  modulus_candidate_occ c.mdl (SquareOuterMachine.modulus q)

def selectorOccupancy (c : FullFieldMachine.Config) : ℕ :=
  FieldSquareDrainMachine.occupancy c.sq+FieldModulusDrainMachine.occupancy c.mdl

theorem selector_occupancy_step (c : FullFieldMachine.Config) :
    selectorOccupancy (FullFieldMachine.step c)≤selectorOccupancy c+6 := by
  have hs := FieldSquareDrainMachine.outer_occupancy_step (FullFieldMachine.squareView c)
  rw [square_view_occupancy] at hs
  have hm := FieldModulusDrainMachine.modulus_occupancy_step c.mdl
  have hq := square_modulus_step (FullFieldMachine.squareView c)
  rw [modulus_square_view] at hq
  have hw := modulus_square_write c (SquareOuterMachine.step (FullFieldMachine.squareView c))
  generalize hp : c.phase=p
  cases p <;> simp only [FullFieldMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp only [selectorOccupancy,square_write_occupancy,FullFieldMachine.sameWrite]
  all_goals omega

theorem field_occupancy_step (c : FullFieldMachine.Config) :
    occupancy (FullFieldMachine.step c)≤occupancy c+7 := by
  have hc := FullFieldComparisonDrainMachine.comparison_occupancy_step c
  have hs := selector_occupancy_step c
  simp only [occupancy,selectorOccupancy] at *
  omega

theorem field_occupancy_run (n : ℕ) (c : FullFieldMachine.Config) :
    occupancy (FullFieldMachine.run n c)≤occupancy c+7*n := by
  induction n generalizing c with
  | zero => simp only [FullFieldMachine.run,Nat.mul_zero,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    rw [FullFieldMachine.run]
    have h := ih (FullFieldMachine.step c)
    have hs := field_occupancy_step c
    omega

end Patience.Orders.Query.FullFieldOwnedDrainMachine

namespace Patience.Orders.Query.PaleyAllOwnedDrainMachine

open Patience.Orders.FieldSearch

theorem field_view_occupancy (c : DecodedPaleyQueryMachine.Config) :
    FullFieldOwnedDrainMachine.occupancy (DecodedPaleyQueryMachine.fieldView c)=
      FullFieldOwnedDrainMachine.occupancy c.field := rfl

theorem field_write_occupancy_exact (c : DecodedPaleyQueryMachine.Config) (q : FullFieldMachine.Config) :
    FullFieldOwnedDrainMachine.occupancy (DecodedPaleyQueryMachine.fieldWrite c q).field=
      FullFieldOwnedDrainMachine.occupancy q := rfl

theorem field_inner_occupancy_step (c : DecodedPaleyQueryMachine.Config) :
    FullFieldOwnedDrainMachine.occupancy (DecodedPaleyQueryMachine.step c).field≤
      FullFieldOwnedDrainMachine.occupancy c.field+7 := by
  have h := FullFieldOwnedDrainMachine.field_occupancy_step (DecodedPaleyQueryMachine.fieldView c)
  rw [field_view_occupancy] at h
  generalize hp : c.phase=p
  cases p <;> simp only [DecodedPaleyQueryMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals first
    | exact Nat.le_add_right _ _
    | (rw [field_write_occupancy_exact]; exact h)

theorem occupancy_step (c : DecodedPaleyQueryMachine.Config) :
    occupancy (DecodedPaleyQueryMachine.step c)≤occupancy c+8 := by
  have hf := field_inner_occupancy_step c
  have ho := PaleyOuterDrainMachine.outer_occupancy_step c
  simp only [occupancy]
  omega

theorem occupancy_run (n : ℕ) (c : DecodedPaleyQueryMachine.Config) :
    occupancy (DecodedPaleyQueryMachine.run n c)≤occupancy c+8*n := by
  induction n generalizing c with
  | zero => simp only [DecodedPaleyQueryMachine.run,Nat.mul_zero,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    rw [DecodedPaleyQueryMachine.run]
    have h := ih (DecodedPaleyQueryMachine.step c)
    have hs := occupancy_step c
    omega

theorem start_occupancy (d : List Unit) (xs ys : List Bool) :
    occupancy (DecodedPaleyQueryMachine.start d xs ys)=d.length+xs.length+ys.length := by
  change 0+PaleyOuterDrainMachine.actualOuterOccupancy (DecodedPaleyQueryMachine.start d xs ys)=_
  simp only [PaleyOuterDrainMachine.outer_start_occupancy,Nat.zero_add]

theorem cleanup_charge_after_source (n : ℕ) (d : List Unit) (xs ys : List Bool) :
    occupancy (DecodedPaleyQueryMachine.run n (DecodedPaleyQueryMachine.start d xs ys))+152≤
      d.length+xs.length+ys.length+8*n+152 := by
  have h := occupancy_run n (DecodedPaleyQueryMachine.start d xs ys)
  rw [start_occupancy] at h
  exact Nat.add_le_add_right h 152

end Patience.Orders.Query.PaleyAllOwnedDrainMachine
