module
public import Patience.OrdersFullFieldOwnedDrain

/-! # The existing FullField owned inventory really is empty
Every subinventory is populated only through its proved field updater.
Equality of shape after the staged drain is obtained by zero real symbol
counts, not a fresh-record overwrite.
-/
@[expose] public section
namespace Patience.Orders.Query

open Patience.Orders.FieldSearch

namespace FieldProductGateDrainMachine

theorem empty_cost (bs : List Bank) (c : ProductGateMachine.Config)
    (h : ∀ b : Bank, get b c=[]) : costFor bs c=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [costFor,h b,List.length_nil,Nat.zero_add,ih,List.length_cons,Nat.add_comm]

theorem own_erase_empty (c : ProductGateMachine.Config) : occupancy (eraseFor inventory c)=0 := by
  have h := empty_cost inventory (eraseFor inventory c) (gate_drain c).2.1
  rw [inventory_cost] at h
  change occupancy (eraseFor inventory c)+17=17 at h
  omega

end FieldProductGateDrainMachine

namespace FieldProductScanBankMachine

theorem empty_cost (bs : List Bank) (c : ProductScanMachine.Config)
    (h : ∀ b : Bank, get b c=[]) : costFor bs c=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [costFor,h b,List.length_nil,Nat.zero_add,ih,List.length_cons,Nat.add_comm]

theorem own_erase_empty (c : ProductScanMachine.Config) : localOccupancy (eraseFor inventory c)=0 := by
  have h := empty_cost inventory (eraseFor inventory c) (bank_drain c).2.1
  rw [inventory_cost] at h
  change localOccupancy (eraseFor inventory c)+7=7 at h
  omega

end FieldProductScanBankMachine

namespace FieldRootGateBankMachine

theorem empty_cost (bs : List Bank) (c : RootGateMachine.Config)
    (h : ∀ b : Bank, get b c=[]) : costFor bs c=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [costFor,h b,List.length_nil,Nat.zero_add,ih,List.length_cons,Nat.add_comm]

theorem own_erase_empty (c : RootGateMachine.Config) : localOccupancy (eraseFor inventory c)=0 := by
  have h := empty_cost inventory (eraseFor inventory c) (bank_drain c).2.1
  rw [inventory_cost] at h
  change localOccupancy (eraseFor inventory c)+6=6 at h
  omega

end FieldRootGateBankMachine

namespace FieldRootScanBankMachine

theorem empty_cost (bs : List Bank) (c : RootScanMachine.Config)
    (h : ∀ b : Bank, get b c=[]) : costFor bs c=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [costFor,h b,List.length_nil,Nat.zero_add,ih,List.length_cons,Nat.add_comm]

theorem own_erase_empty (c : RootScanMachine.Config) : localOccupancy (eraseFor inventory c)=0 := by
  have h := empty_cost inventory (eraseFor inventory c) (bank_drain c).2.1
  rw [inventory_cost] at h
  change localOccupancy (eraseFor inventory c)+7=7 at h
  omega

end FieldRootScanBankMachine

namespace FieldSquareBankMachine

theorem empty_cost (bs : List Bank) (c : SquareOuterMachine.Config)
    (h : ∀ b : Bank, get b c=[]) : costFor bs c=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [costFor,h b,List.length_nil,Nat.zero_add,ih,List.length_cons,Nat.add_comm]

theorem own_erase_empty (c : SquareOuterMachine.Config) : localOccupancy (eraseFor inventory c)=0 := by
  have h := empty_cost inventory (eraseFor inventory c) (bank_drain c).2.1
  rw [inventory_cost] at h
  change localOccupancy (eraseFor inventory c)+6=6 at h
  omega

end FieldSquareBankMachine

namespace FieldModulusBankMachine

theorem empty_cost (bs : List Bank) (c : CountedModulusMachine.Config)
    (h : ∀ b : Bank, get b c=[]) : costFor bs c=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [costFor,h b,List.length_nil,Nat.zero_add,ih,List.length_cons,Nat.add_comm]

theorem own_erase_empty (c : CountedModulusMachine.Config) : localOccupancy (eraseFor inventory c)=0 := by
  have h := empty_cost inventory (eraseFor inventory c) (bank_drain c).2.1
  rw [inventory_cost] at h
  change localOccupancy (eraseFor inventory c)+18=18 at h
  omega

end FieldModulusBankMachine

namespace FullFieldComparisonDrainMachine

theorem empty_cost (bs : List Bank) (c : FullFieldMachine.Config)
    (h : ∀ b : Bank, get b c=[]) : costFor bs c=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [costFor,h b,List.length_nil,Nat.zero_add,ih,List.length_cons,Nat.add_comm]

theorem own_erase_empty (c : FullFieldMachine.Config) : occupancy (eraseFor inventory c)=0 := by
  have h := empty_cost inventory (eraseFor inventory c) (comparison_drain c).2.1
  rw [inventory_cost] at h
  change occupancy (eraseFor inventory c)+8=8 at h
  omega

end FullFieldComparisonDrainMachine

namespace FullFieldOwnedDrainMachine

theorem product_scan_clean_occupancy (c : ProductScanMachine.Config) :
    FieldProductScanDrainMachine.occupancy (FieldProductScanDrainMachine.cleaned c)=0 := by
  have e := FieldProductScanBankMachine.erase_preserves_gate FieldProductScanBankMachine.inventory
    (FieldProductScanDrainMachine.gateCleaned c)
  have hG := FieldProductGateDrainMachine.own_erase_empty c.gate
  have hL := FieldProductScanBankMachine.own_erase_empty (FieldProductScanDrainMachine.gateCleaned c)
  change FieldProductGateDrainMachine.occupancy (FieldProductScanBankMachine.eraseFor
      FieldProductScanBankMachine.inventory (FieldProductScanDrainMachine.gateCleaned c)).gate+
    FieldProductScanBankMachine.localOccupancy (FieldProductScanBankMachine.eraseFor
      FieldProductScanBankMachine.inventory (FieldProductScanDrainMachine.gateCleaned c))=0
  rw [e,hL]
  change FieldProductGateDrainMachine.occupancy (FieldProductGateDrainMachine.eraseFor
      FieldProductGateDrainMachine.inventory c.gate)+0=0
  rw [hG]

theorem root_gate_clean_occupancy (c : RootGateMachine.Config) :
    FieldRootGateDrainMachine.occupancy (FieldRootGateDrainMachine.cleaned c)=0 := by
  let q := FieldRootGateDrainMachine.childrenCleaned c
  have frame := FieldRootGateBankMachine.erase_preserves_frame FieldRootGateBankMachine.inventory q
  have es := congrArg (·.2.2.2.1) frame
  have em := congrArg (·.2.2.2.2) frame
  have es' : (FieldRootGateDrainMachine.cleaned c).square=q.square := by
    simpa only [FieldRootGateDrainMachine.cleaned,FieldRootGateBankMachine.frame] using es
  have em' : (FieldRootGateDrainMachine.cleaned c).multiple=q.multiple := by
    simpa only [FieldRootGateDrainMachine.cleaned,FieldRootGateBankMachine.frame] using em
  have el : FieldRootGateBankMachine.localOccupancy (FieldRootGateDrainMachine.cleaned c)=0 :=
    FieldRootGateBankMachine.own_erase_empty q
  have hSq : q.square=FieldProductGateDrainMachine.eraseFor FieldProductGateDrainMachine.inventory c.square := by
    simp [q,FieldRootGateDrainMachine.childrenCleaned,FieldRootGateDrainMachine.childCleaned,
      FieldRootGateDrainMachine.writeChild,FieldRootGateDrainMachine.child]
  have hs : FieldProductGateDrainMachine.occupancy q.square=0 :=
    hSq.symm ▸ FieldProductGateDrainMachine.own_erase_empty c.square
  have hMu : q.multiple=FieldProductGateDrainMachine.eraseFor FieldProductGateDrainMachine.inventory c.multiple := by
    simp [q,FieldRootGateDrainMachine.childrenCleaned,FieldRootGateDrainMachine.childCleaned,
      FieldRootGateDrainMachine.writeChild,FieldRootGateDrainMachine.child]
  have hm : FieldProductGateDrainMachine.occupancy q.multiple=0 :=
    hMu.symm ▸ FieldProductGateDrainMachine.own_erase_empty c.multiple
  simp only [FieldRootGateDrainMachine.occupancy,es',em',el,hs,hm,Nat.add_zero]

theorem root_scan_clean_occupancy (c : RootScanMachine.Config) :
    FieldRootScanDrainMachine.occupancy (FieldRootScanDrainMachine.cleaned c)=0 := by
  have e := FieldRootScanBankMachine.erase_preserves_gate FieldRootScanBankMachine.inventory
    (FieldRootScanDrainMachine.gateCleaned c)
  have hG := root_gate_clean_occupancy c.gate
  have hL := FieldRootScanBankMachine.own_erase_empty (FieldRootScanDrainMachine.gateCleaned c)
  change FieldRootGateDrainMachine.occupancy (FieldRootScanBankMachine.eraseFor
      FieldRootScanBankMachine.inventory (FieldRootScanDrainMachine.gateCleaned c)).gate+
    FieldRootScanBankMachine.localOccupancy (FieldRootScanBankMachine.eraseFor
      FieldRootScanBankMachine.inventory (FieldRootScanDrainMachine.gateCleaned c))=0
  rw [e,hL]
  change FieldRootGateDrainMachine.occupancy (FieldRootGateDrainMachine.cleaned c.gate)+0=0
  rw [hG]

theorem square_set_preserves_root_scan (b : FieldSquareBankMachine.Bank)
    (c : SquareOuterMachine.Config) (xs : List (FieldSquareBankMachine.Symbol b)) :
    FieldRootScanDrainMachine.occupancy (FieldSquareBankMachine.set b c xs).inner.scan=
      FieldRootScanDrainMachine.occupancy c.inner.scan := by
  cases b <;> simp only [FieldSquareBankMachine.set,FieldRootScanDrainMachine.occupancy,
    FieldRootScanBankMachine.localOccupancy,FieldRootGateDrainMachine.occupancy,
    FieldRootGateBankMachine.localOccupancy,FieldProductGateDrainMachine.occupancy,FieldProductGateDrainMachine.fan]

theorem square_erase_preserves_root_scan (bs : List FieldSquareBankMachine.Bank) (c : SquareOuterMachine.Config) :
    FieldRootScanDrainMachine.occupancy (FieldSquareBankMachine.eraseFor bs c).inner.scan=
      FieldRootScanDrainMachine.occupancy c.inner.scan := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => simp only [FieldSquareBankMachine.eraseFor,ih,square_set_preserves_root_scan]

theorem square_clean_occupancy (c : SquareOuterMachine.Config) :
    FieldSquareDrainMachine.occupancy (FieldSquareDrainMachine.cleaned c)=0 := by
  have h0 := square_erase_preserves_root_scan FieldSquareBankMachine.inventory (FieldSquareDrainMachine.scanCleaned c)
  have h1 := root_scan_clean_occupancy c.inner.scan
  have h2 := FieldSquareBankMachine.own_erase_empty (FieldSquareDrainMachine.scanCleaned c)
  change FieldRootScanDrainMachine.occupancy (FieldSquareBankMachine.eraseFor
    FieldSquareBankMachine.inventory (FieldSquareDrainMachine.scanCleaned c)).inner.scan+
    FieldSquareBankMachine.localOccupancy (FieldSquareBankMachine.eraseFor
      FieldSquareBankMachine.inventory (FieldSquareDrainMachine.scanCleaned c))=0
  rw [h0,h2]
  change FieldRootScanDrainMachine.occupancy (FieldRootScanDrainMachine.cleaned c.inner.scan)+0=0
  rw [h1]

theorem modulus_set_preserves_product_scan (b : FieldModulusBankMachine.Bank)
    (c : CountedModulusMachine.Config) (xs : List (FieldModulusBankMachine.Symbol b)) :
    FieldProductScanDrainMachine.occupancy (FieldModulusDrainMachine.sourceScan (FieldModulusBankMachine.set b c xs))=
      FieldProductScanDrainMachine.occupancy (FieldModulusDrainMachine.sourceScan c) := by
  cases b <;> simp only [FieldModulusBankMachine.set,FieldModulusDrainMachine.sourceScan,
    FieldProductScanDrainMachine.occupancy,FieldProductScanBankMachine.localOccupancy,
    FieldProductGateDrainMachine.occupancy,FieldProductGateDrainMachine.fan,FieldProductGateDrainMachine.lookup]

theorem modulus_erase_preserves_product_scan (bs : List FieldModulusBankMachine.Bank)
    (c : CountedModulusMachine.Config) :
    FieldProductScanDrainMachine.occupancy (FieldModulusDrainMachine.sourceScan (FieldModulusBankMachine.eraseFor bs c))=
      FieldProductScanDrainMachine.occupancy (FieldModulusDrainMachine.sourceScan c) := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => simp only [FieldModulusBankMachine.eraseFor,ih,modulus_set_preserves_product_scan]

theorem modulus_clean_occupancy (c : CountedModulusMachine.Config) :
    FieldModulusDrainMachine.occupancy (FieldModulusDrainMachine.cleaned c)=0 := by
  have h0 := modulus_erase_preserves_product_scan FieldModulusBankMachine.inventory (FieldModulusDrainMachine.scanCleaned c)
  have h1 := product_scan_clean_occupancy (FieldModulusDrainMachine.sourceScan c)
  have h2 := FieldModulusBankMachine.own_erase_empty (FieldModulusDrainMachine.scanCleaned c)
  change FieldProductScanDrainMachine.occupancy (FieldModulusDrainMachine.sourceScan
      (FieldModulusBankMachine.eraseFor FieldModulusBankMachine.inventory (FieldModulusDrainMachine.scanCleaned c)))+
    FieldModulusBankMachine.localOccupancy (FieldModulusBankMachine.eraseFor
      FieldModulusBankMachine.inventory (FieldModulusDrainMachine.scanCleaned c))=0
  rw [h0,h2]
  change FieldProductScanDrainMachine.occupancy
      (FieldProductScanDrainMachine.cleaned (FieldModulusDrainMachine.sourceScan c))+0=0
  rw [h1]

/-- All 103 actual selected FullField data-bank owners have zero
occupancy at the staged terminal frame. External aliases are outside
this inventory and are not modified by this conclusion. -/
theorem full_field_empty (c : FullFieldMachine.Config) : occupancy (cleaned c)=0 := by
  let d := modulusCleaned c
  have frame := FullFieldComparisonDrainMachine.erase_preserves_borrowed FullFieldComparisonDrainMachine.inventory d
  have hs := congrArg (·.2.2.2.2.2) frame
  have hm := congrArg (·.2.2.2.2.1) frame
  have hs' : (cleaned c).sq=d.sq := hs
  have hm' : (cleaned c).mdl=d.mdl := hm
  have hS := square_clean_occupancy c.sq
  have hM := modulus_clean_occupancy c.mdl
  have hC := FullFieldComparisonDrainMachine.own_erase_empty d
  have es : d.sq=FieldSquareDrainMachine.cleaned c.sq := by simp only [d,modulusCleaned,squareCleaned]
  have em : d.mdl=FieldModulusDrainMachine.cleaned c.mdl := by simp only [d,modulusCleaned]
  change FieldSquareDrainMachine.occupancy (cleaned c).sq+FieldModulusDrainMachine.occupancy (cleaned c).mdl+
    FullFieldComparisonDrainMachine.occupancy (FullFieldComparisonDrainMachine.eraseFor
      FullFieldComparisonDrainMachine.inventory d)=0
  rw [hs',hm',es,em,hS,hM,hC]

end FullFieldOwnedDrainMachine

end Patience.Orders.Query
