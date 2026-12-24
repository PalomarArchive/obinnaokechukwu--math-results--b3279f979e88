module
public import Patience.OrdersFieldModulusDrain

/-! # Entry occupancy charges the three exact physical modulus cleanup stages -/
@[expose] public section
namespace Patience.Orders.Query.FieldModulusDrainMachine

open Patience.Orders.FieldSearch

def replaceScan (c : CountedModulusMachine.Config) (r : ProductScanMachine.Config) :
    CountedModulusMachine.Config :=
  {c with scan := {c.scan with split := {c.scan.split with row := {c.scan.split.row with scan := r}}}}

theorem entry_replace (c : CountedModulusMachine.Config) (r : ProductScanMachine.Config)
    (hw : r.gate.lookup.word=(sourceScan c).gate.lookup.word)
    (hu : r.gate.u.source=(sourceScan c).gate.u.source)
    (hv : r.gate.v.source=(sourceScan c).gate.v.source) :
    FieldModulusBankMachine.localOccupancy (replaceScan c r)=FieldModulusBankMachine.localOccupancy c := by
  simp only [FieldModulusBankMachine.localOccupancy,replaceScan,sourceScan] at hw hu hv ⊢
  rw [hw,hu,hv]

theorem local_occupancy_scanCleaned (c : CountedModulusMachine.Config) :
    FieldModulusBankMachine.localOccupancy (scanCleaned c)=FieldModulusBankMachine.localOccupancy c := by
  have hp := (FieldProductScanDrainMachine.cleaned_empty (sourceScan c)).2.2
  have hw := congrArg (·.2.2.2) hp
  have hu := congrArg (·.1) hp
  have hv := congrArg (·.2.1) hp
  change FieldModulusBankMachine.localOccupancy
    (replaceScan c (FieldProductScanDrainMachine.cleaned (sourceScan c)))=_
  exact entry_replace c _ hw hu hv

private theorem cost_sum (a b l : ℕ) : (a+18)+(b+9)+(l+19)=(a+b+l)+46 := by omega

theorem stage_budget (c : CountedModulusMachine.Config) :
    (FieldProductGateDrainMachine.occupancy (sourceScan c).gate+18)+
    (FieldProductScanBankMachine.localOccupancy (sourceScan c)+9)+
    (FieldModulusBankMachine.localOccupancy (scanCleaned c)+19)=occupancy c+46 := by
  rw [local_occupancy_scanCleaned,cost_sum]
  rfl

end Patience.Orders.Query.FieldModulusDrainMachine
