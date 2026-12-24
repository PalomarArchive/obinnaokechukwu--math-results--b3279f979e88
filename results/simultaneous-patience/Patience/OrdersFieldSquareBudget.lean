module
public import Patience.OrdersFieldSquareDrain

/-! # Entry occupancy charges the five exact physical square cleanup stages -/
@[expose] public section
namespace Patience.Orders.Query.FieldSquareDrainMachine

open Patience.Orders.FieldSearch

theorem terminal_scan_gate (c : SquareOuterMachine.Config) :
    (scanCleaned c).inner.scan.gate=(FieldRootScanDrainMachine.gateCleaned c.inner.scan).gate := by
  change (FieldRootScanBankMachine.eraseFor FieldRootScanBankMachine.inventory
    (FieldRootScanDrainMachine.gateCleaned c.inner.scan)).gate=_
  exact FieldRootScanBankMachine.erase_preserves_gate _ _

private theorem local_replace_scan (c : SquareOuterMachine.Config) (s : RootScanMachine.Config)
    (hy : s.gate.y.source=c.inner.scan.gate.y.source)
    (hv : s.gate.multiple.v.source=c.inner.scan.gate.multiple.v.source) :
    FieldSquareBankMachine.localOccupancy {c with inner := {c.inner with scan := s}}=
      FieldSquareBankMachine.localOccupancy c := by
  simp only [FieldSquareBankMachine.localOccupancy,hy,hv]

theorem local_occupancy_scanCleaned (c : SquareOuterMachine.Config) :
    FieldSquareBankMachine.localOccupancy (scanCleaned c)=FieldSquareBankMachine.localOccupancy c := by
  have e := terminal_scan_gate c
  have h := FieldRootGateBankMachine.erase_preserves_frame FieldRootGateBankMachine.inventory
    (FieldRootGateDrainMachine.childrenCleaned c.inner.scan.gate)
  have hy := congrArg (·.1) h
  have hmult := congrArg (·.2.2.2.2) h
  have hv := FieldProductGateDrainMachine.erase_preserves_persistent FieldProductGateDrainMachine.inventory
    c.inner.scan.gate.multiple
  have hvs := congrArg (·.2.1) hv
  have hy' : (FieldRootGateDrainMachine.cleaned c.inner.scan.gate).y.source=c.inner.scan.gate.y.source := by
    simpa only [FieldRootGateDrainMachine.cleaned,FieldRootGateBankMachine.frame,
      FieldRootGateDrainMachine.childrenCleaned,FieldRootGateDrainMachine.childCleaned,
      FieldRootGateDrainMachine.writeChild,ite_true,ite_false,Bool.false_eq_true] using hy
  have he : (FieldRootGateDrainMachine.cleaned c.inner.scan.gate).multiple=
      (FieldRootGateDrainMachine.childrenCleaned c.inner.scan.gate).multiple := by
    simpa only [FieldRootGateDrainMachine.cleaned,FieldRootGateBankMachine.frame] using hmult
  have hv0 : (FieldRootGateDrainMachine.childrenCleaned c.inner.scan.gate).multiple=
      FieldProductGateDrainMachine.eraseFor FieldProductGateDrainMachine.inventory c.inner.scan.gate.multiple := by
    simp [FieldRootGateDrainMachine.childrenCleaned,FieldRootGateDrainMachine.childCleaned,
      FieldRootGateDrainMachine.writeChild,FieldRootGateDrainMachine.child]
  have hv' : (FieldRootGateDrainMachine.cleaned c.inner.scan.gate).multiple.v.source=
      c.inner.scan.gate.multiple.v.source := by
    rw [he,hv0]
    simpa only [FieldProductGateDrainMachine.persistent] using hvs
  unfold scanCleaned
  apply local_replace_scan
  · change (scanCleaned c).inner.scan.gate.y.source=_
    rw [e]
    exact hy'
  · change (scanCleaned c).inner.scan.gate.multiple.v.source=_
    rw [e]
    exact hv'

private theorem cost_sum (a b g r s : ℕ) :
    (a+18)+(b+18)+(g+8)+(r+9)+(s+7)=(a+b+g+r+s)+60 := by omega

theorem stage_budget (c : SquareOuterMachine.Config) :
    (FieldProductGateDrainMachine.occupancy c.inner.scan.gate.square+18)+
    (FieldProductGateDrainMachine.occupancy c.inner.scan.gate.multiple+18)+
    (FieldRootGateBankMachine.localOccupancy c.inner.scan.gate+8)+
    (FieldRootScanBankMachine.localOccupancy c.inner.scan+9)+
    (FieldSquareBankMachine.localOccupancy (scanCleaned c)+7)=occupancy c+60 := by
  rw [local_occupancy_scanCleaned,cost_sum]
  rfl

end Patience.Orders.Query.FieldSquareDrainMachine
