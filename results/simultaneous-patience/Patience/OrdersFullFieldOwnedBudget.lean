module
public import Patience.OrdersFullFieldOwnedDrain

/-! # Sum of the nine finite-stack FullField cleanup stage budgets -/
@[expose] public section
namespace Patience.Orders.Query.FullFieldOwnedDrainMachine

open Patience.Orders.FieldSearch

def squareStages (c : FullFieldMachine.Config) : ℕ :=
  (FieldProductGateDrainMachine.occupancy c.sq.inner.scan.gate.square+18)+
  (FieldProductGateDrainMachine.occupancy c.sq.inner.scan.gate.multiple+18)+
  (FieldRootGateBankMachine.localOccupancy c.sq.inner.scan.gate+8)+
  (FieldRootScanBankMachine.localOccupancy c.sq.inner.scan+9)+
  (FieldSquareBankMachine.localOccupancy c.sq+7)+1

def modulusStages (c : FullFieldMachine.Config) : ℕ :=
  (FieldProductGateDrainMachine.occupancy (FieldModulusDrainMachine.sourceScan c.mdl).gate+18)+
  (FieldProductScanBankMachine.localOccupancy (FieldModulusDrainMachine.sourceScan c.mdl)+9)+
  (FieldModulusBankMachine.localOccupancy c.mdl+20)

theorem square_stages_price (c : FullFieldMachine.Config) :
    squareStages c=FieldSquareDrainMachine.occupancy c.sq+61 := by
  have he := FieldSquareDrainMachine.stage_budget c.sq
  rw [FieldSquareDrainMachine.local_occupancy_scanCleaned] at he
  unfold squareStages
  omega

theorem modulus_stages_price (c : FullFieldMachine.Config) :
    modulusStages c=FieldModulusDrainMachine.occupancy c.mdl+47 := by
  have he := FieldModulusDrainMachine.stage_budget c.mdl
  rw [FieldModulusDrainMachine.local_occupancy_scanCleaned] at he
  unfold modulusStages
  omega

theorem full_field_stage_budget (c : FullFieldMachine.Config) :
    squareStages c+modulusStages c+(FullFieldComparisonDrainMachine.occupancy c+9)=occupancy c+117 := by
  rw [square_stages_price,modulus_stages_price]
  unfold occupancy
  omega

end Patience.Orders.Query.FullFieldOwnedDrainMachine
