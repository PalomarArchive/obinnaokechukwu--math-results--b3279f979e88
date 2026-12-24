module
public import Patience.OrdersFieldProductScanDrain

/-! # Actual preceding ProductScan steps pay for its 24 owner banks
Child gate scratch and the enclosing unary index-copy owner
form one potential under the existing gateView/gateWrite aliases.
-/
@[expose] public section
namespace Patience.Orders.Query.FieldProductScanDrainMachine

open Patience.Orders.FieldSearch
open FieldProductGateDrainMachine (fan)

def fanAll (c : StackFanoutMachine.Config A) : ℕ := c.source.length+fan c

theorem fan_all_step (c : StackFanoutMachine.Config A) :
    fanAll (StackFanoutMachine.step c) ≤ fanAll c+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [StackFanoutMachine.step,hp]
  all_goals try split
  all_goals simp_all [fanAll,fan]
  all_goals omega

theorem lookup_index_nonincreasing (c : TernaryLookupMachine.Config) :
    (TernaryLookupMachine.step c).index.length ≤ c.index.length := by
  generalize hp : c.pc=p
  cases p <;> simp only [TernaryLookupMachine.step,hp]
  all_goals try split
  all_goals simp_all

def childPotential (c : ProductGateMachine.Config) : ℕ :=
  FieldProductGateDrainMachine.occupancy c+c.index.source.length

theorem child_convolution_bound (c : ProductGateMachine.Config) :
    childPotential (ProductGateMachine.convolutionWrite c
      (TernaryConvolutionInput.step (ProductGateMachine.convolutionView c))) ≤ childPotential c+1 := by
  have h := FieldProductGateDrainMachine.convolution_alias_step c
  unfold childPotential
  change FieldProductGateDrainMachine.occupancy (ProductGateMachine.convolutionWrite c
      (TernaryConvolutionInput.step (ProductGateMachine.convolutionView c)))+c.index.source.length ≤ _
  omega

theorem child_lookup_bound (c : ProductGateMachine.Config) :
    childPotential (ProductGateMachine.lookupWrite c
      (TernaryLookupMachine.step (ProductGateMachine.lookupView c))) ≤ childPotential c+1 := by
  have h := FieldProductGateDrainMachine.lookup_alias_step c
  have hl := lookup_index_nonincreasing (ProductGateMachine.lookupView c)
  unfold childPotential
  change FieldProductGateDrainMachine.occupancy (ProductGateMachine.lookupWrite c
      (TernaryLookupMachine.step (ProductGateMachine.lookupView c)))+
      (TernaryLookupMachine.step (ProductGateMachine.lookupView c)).index.length ≤ _
  change (TernaryLookupMachine.step (ProductGateMachine.lookupView c)).index.length ≤ c.index.source.length at hl
  omega

set_option maxHeartbeats 1000000 in
theorem child_potential_step (c : ProductGateMachine.Config) :
    childPotential (ProductGateMachine.step c) ≤ childPotential c+1 := by
  have hu := FieldProductGateDrainMachine.fan_step c.u
  have hv := FieldProductGateDrainMachine.fan_step c.v
  have hi := fan_all_step c.index
  have hc := child_convolution_bound c
  have hl := child_lookup_bound c
  generalize hp : c.phase=p
  cases p <;> simp only [ProductGateMachine.step,hp]
  all_goals try split
  all_goals try exact hc
  all_goals try exact hl
  all_goals simp_all [childPotential,FieldProductGateDrainMachine.occupancy,fan,fanAll,
    FieldProductGateDrainMachine.lookup]
  all_goals omega

theorem scan_alias_step (c : ProductScanMachine.Config) :
    occupancy (ProductScanMachine.gateWrite c (ProductGateMachine.step (ProductScanMachine.gateView c))) ≤
      occupancy c+1 := by
  have h := child_potential_step (ProductScanMachine.gateView c)
  simp only [occupancy,FieldProductScanBankMachine.localOccupancy,childPotential,
    ProductScanMachine.gateWrite,ProductScanMachine.gateView,FieldProductGateDrainMachine.occupancy,
    fan,FieldProductGateDrainMachine.lookup] at *
  omega

set_option maxHeartbeats 1000000 in
theorem scan_occupancy_step (c : ProductScanMachine.Config) :
    occupancy (ProductScanMachine.step c) ≤ occupancy c+1 := by
  have hi := fan_all_step c.index
  have hg := scan_alias_step c
  generalize hp : c.phase=p
  cases p <;> simp only [ProductScanMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals try exact hg
  all_goals simp_all [occupancy,FieldProductScanBankMachine.localOccupancy,FieldProductGateDrainMachine.occupancy,
    fan,fanAll,FieldProductGateDrainMachine.lookup,ProductScanMachine.restart]
  all_goals omega

theorem scan_occupancy_run (n : ℕ) (c : ProductScanMachine.Config) :
    occupancy (ProductScanMachine.run n c) ≤ occupancy c+n := by
  induction n generalizing c with
  | zero => simp only [ProductScanMachine.run,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    rw [ProductScanMachine.run]
    have h := ih (ProductScanMachine.step c)
    have hs := scan_occupancy_step c
    omega

theorem scan_start_occupancy (w u v : List K) :
    occupancy (ProductScanMachine.start w u v)=0 := rfl

theorem source_start_index_alias (w u v : List K) :
    (ProductScanMachine.start w u v).gate.index.source=[] := rfl

theorem source_step_index_alias (c : ProductScanMachine.Config) (h : c.gate.index.source=[]) :
    (ProductScanMachine.step c).gate.index.source=[] := by
  generalize hp : c.phase=p
  cases p <;> simp only [ProductScanMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp_all [ProductScanMachine.gateWrite,ProductScanMachine.restart]

theorem source_run_index_alias (n : ℕ) (c : ProductScanMachine.Config) (h : c.gate.index.source=[]) :
    (ProductScanMachine.run n c).gate.index.source=[] := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih => exact ih (ProductScanMachine.step c) (source_step_index_alias c h)

private theorem joined_budget (g l : ℕ) : (g+18)+(l+8)=(g+l)+26 := by omega

theorem source_cleanup_budget (n : ℕ) (w u v : List K) :
    let c := ProductScanMachine.run n (ProductScanMachine.start w u v)
    (FieldProductGateDrainMachine.occupancy c.gate+18)+
      (FieldProductScanBankMachine.localOccupancy (gateCleaned c)+8) ≤ n+26 := by
  let c := ProductScanMachine.run n (ProductScanMachine.start w u v)
  have h := scan_occupancy_run n (ProductScanMachine.start w u v)
  rw [scan_start_occupancy,Nat.zero_add] at h
  change (FieldProductGateDrainMachine.occupancy c.gate+18)+
    (FieldProductScanBankMachine.localOccupancy (gateCleaned c)+8)≤n+26
  rw [local_occupancy_gateCleaned,joined_budget]
  exact Nat.add_le_add_right h 26

end Patience.Orders.Query.FieldProductScanDrainMachine
