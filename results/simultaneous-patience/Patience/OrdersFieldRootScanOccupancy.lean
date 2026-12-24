module
public import Patience.OrdersFieldRootScanDrain
public import Patience.OrdersFieldRootGateOccupancy

/-! # RootScan physical owner potential and associated stage budgets -/
@[expose] public section
namespace Patience.Orders.Query.FieldRootScanDrainMachine

open Patience.Orders.FieldSearch
open FieldProductGateDrainMachine (fan lookup)

def fanAll (c : StackFanoutMachine.Config A) : ℕ := c.source.length+fan c

theorem fan_all_step (c : StackFanoutMachine.Config A) :
    fanAll (StackFanoutMachine.step c) ≤ fanAll c+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [StackFanoutMachine.step,hp]
  all_goals try split
  all_goals simp_all [fanAll,fan]
  all_goals omega

theorem scan_alias_bound (c : RootScanMachine.Config) :
    occupancy (RootScanMachine.gateWrite c (RootGateMachine.step (RootScanMachine.gateView c))) ≤
      occupancy c+3 := by
  have h := FieldRootGateDrainMachine.root_with_index_step (RootScanMachine.gateView c)
  simp only [occupancy,FieldRootScanBankMachine.localOccupancy,FieldRootGateDrainMachine.withIndex,
    FieldRootGateDrainMachine.occupancy,FieldRootGateBankMachine.localOccupancy,RootScanMachine.gateView,
    RootScanMachine.gateWrite] at *
  omega

theorem gate_restart_occupancy (g : RootGateMachine.Config) :
    FieldRootGateDrainMachine.occupancy (RootScanMachine.restart g)=FieldRootGateDrainMachine.occupancy g := by
  simp only [FieldRootGateDrainMachine.occupancy,FieldRootGateBankMachine.localOccupancy,
    FieldProductGateDrainMachine.occupancy,fan,lookup,RootScanMachine.restart,ProductScanMachine.restart]

set_option maxHeartbeats 1100000 in
theorem scan_occupancy_step (c : RootScanMachine.Config) :
    occupancy (RootScanMachine.step c) ≤ occupancy c+3 := by
  have hi := fan_all_step c.index
  have hg := scan_alias_bound c
  generalize hp : c.phase=p
  cases p with
  | drain r =>
    cases r <;> simp only [RootScanMachine.step,hp,RootScanMachine.residual]
    all_goals split
    all_goals clear hg
    all_goals simp_all [occupancy,FieldRootScanBankMachine.localOccupancy,FieldRootGateDrainMachine.occupancy,
      FieldRootGateBankMachine.localOccupancy,FieldProductGateDrainMachine.occupancy,RootScanMachine.setResidual,fan,lookup]
    all_goals omega
  | advance =>
    simp only [RootScanMachine.step,hp,occupancy,FieldRootScanBankMachine.localOccupancy,gate_restart_occupancy,List.length_cons]
    omega
  | _ =>
    simp only [RootScanMachine.step,hp]
    try split
    try split
    all_goals try exact hg
    all_goals clear hg
    all_goals simp_all [occupancy,FieldRootScanBankMachine.localOccupancy,FieldRootGateDrainMachine.occupancy,
      FieldRootGateBankMachine.localOccupancy,FieldProductGateDrainMachine.occupancy,fanAll,fan,lookup]
    first | done | omega

theorem scan_occupancy_run (n : ℕ) (c : RootScanMachine.Config) :
    occupancy (RootScanMachine.run n c) ≤ occupancy c+3*n := by
  induction n generalizing c with
  | zero => simp only [RootScanMachine.run,Nat.mul_zero,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    rw [RootScanMachine.run]
    have h := ih (RootScanMachine.step c)
    have hs := scan_occupancy_step c
    omega

theorem scan_start_occupancy (m x y v : List K) :
    occupancy (RootScanMachine.start m x y v)=0 := rfl

theorem source_start_index_alias (m x y v : List K) : (RootScanMachine.start m x y v).gate.index=[] := rfl

theorem source_step_index_alias (c : RootScanMachine.Config) (h : c.gate.index=[]) :
    (RootScanMachine.step c).gate.index=[] := by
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
    all_goals simp_all [RootScanMachine.gateWrite,RootScanMachine.restart]

theorem source_run_index_alias (n : ℕ) (c : RootScanMachine.Config) (h : c.gate.index=[]) :
    (RootScanMachine.run n c).gate.index=[] := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih => exact ih (RootScanMachine.step c) (source_step_index_alias c h)

private theorem all_stage_cost (a b l z : ℕ) :
    (a+18)+(b+18)+(l+8)+(z+8)=(a+b+l+z)+52 := by omega

/-- The four actual phase budgets count each of the 47 scratch owners
once. They are bounded by the real previous RootScan transitions
times three plus 52 finite observations/handoffs. -/
theorem source_cleanup_budget (n : ℕ) (m x y v : List K) :
    let c := RootScanMachine.run n (RootScanMachine.start m x y v)
    (FieldProductGateDrainMachine.occupancy c.gate.square+18)+
      (FieldProductGateDrainMachine.occupancy c.gate.multiple+18)+
      (FieldRootGateBankMachine.localOccupancy c.gate+8)+
      (FieldRootScanBankMachine.localOccupancy c+8) ≤ 3*n+52 := by
  let c := RootScanMachine.run n (RootScanMachine.start m x y v)
  have h := scan_occupancy_run n (RootScanMachine.start m x y v)
  rw [scan_start_occupancy,Nat.zero_add] at h
  change (FieldProductGateDrainMachine.occupancy c.gate.square+18)+
    (FieldProductGateDrainMachine.occupancy c.gate.multiple+18)+
    (FieldRootGateBankMachine.localOccupancy c.gate+8)+
    (FieldRootScanBankMachine.localOccupancy c+8)≤3*n+52
  rw [all_stage_cost]
  exact Nat.add_le_add_right h 52

end Patience.Orders.Query.FieldRootScanDrainMachine
