module
public import Patience.OrdersPaleyAllOwnedDrain

/-! # All 134 actual Paley-owned stacks are empty after cleanup -/
@[expose] public section
namespace Patience.Orders.Query.PaleyAllOwnedDrainMachine

open Patience.Orders.FieldSearch

theorem nested_empty_cost (bs : List PaleyDecoderDrainMachine.Bank) (c : PaleyAddressDecodeMachine.Config)
    (h : PaleyDecoderDrainMachine.Bank.count∉bs)
    (he : ∀ b : PaleyDecoderDrainMachine.Bank, b≠.count → PaleyDecoderDrainMachine.get b c=[]) :
    PaleyDecoderDrainMachine.costFor bs c=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b≠.count := by
      intro e
      subst b
      exact h List.mem_cons_self
    have ht : PaleyDecoderDrainMachine.Bank.count∉bs := fun hm => h (List.mem_cons_of_mem _ hm)
    simp only [PaleyDecoderDrainMachine.costFor,he b hb,List.length_nil,Nat.zero_add,ih ht,List.length_cons,
      Nat.add_comm]

theorem nested_owned_empty (c : PaleyAddressDecodeMachine.Config)
    (he : ∀ b : PaleyDecoderDrainMachine.Bank, b≠.count → PaleyDecoderDrainMachine.get b c=[]) :
    PaleyOuterDrainMachine.ownedDecoder c=0 := by
  have h := nested_empty_cost PaleyDecoderDrainMachine.nestedInventory c (by decide) he
  change PaleyDecoderDrainMachine.costFor PaleyDecoderDrainMachine.nestedInventory c=13 at h
  have ho := PaleyDecoderDrainMachine.nested_cost_exact c
  rw [h,PaleyOuterDrainMachine.owned_decoder_split] at ho
  omega

theorem outer_cleaned_occupancy (c : DecodedPaleyQueryMachine.Config) :
    PaleyOuterDrainMachine.actualOuterOccupancy (PaleyOuterDrainMachine.cleaned c)=0 := by
  obtain ⟨hdec,hdeg,hout,_⟩ := PaleyOuterDrainMachine.cleaned_all_outer c
  let q := PaleyOuterDrainMachine.cleaned c
  have hL : PaleyOuterDrainMachine.ownedDecoder q.left=0 :=
    nested_owned_empty q.left (fun b hb => (hdec b hb).1)
  have hR : PaleyOuterDrainMachine.ownedDecoder q.right=0 :=
    nested_owned_empty q.right (fun b hb => (hdec b hb).2)
  have hA : q.degree.source=[] := hdeg .source
  have hB : q.degree.scratch=[] := hdeg .scratch
  have hC : q.degree.copyA=[] := hdeg .copyA
  have hD : q.degree.copyB=[] := hdeg .copyB
  change PaleyOuterDrainMachine.actualOuterOccupancy q=0
  rw [PaleyOuterDrainMachine.actual_outer_split,hL,hR,hout]
  simp only [PaleyOuterDrainMachine.fanoutOccupancy,hA,hB,hC,hD,List.length_nil,Nat.add_zero]

theorem field_empty (c : DecodedPaleyQueryMachine.Config) :
    FullFieldOwnedDrainMachine.occupancy (cleaned c).field=0 := by
  have e := PaleyOuterDrainMachine.cleaned_field (fieldCleaned c)
  change FullFieldOwnedDrainMachine.occupancy (PaleyOuterDrainMachine.cleaned (fieldCleaned c)).field=0
  rw [e]
  change FullFieldOwnedDrainMachine.occupancy (FullFieldOwnedDrainMachine.cleaned c.field)=0
  exact FullFieldOwnedDrainMachine.full_field_empty c.field

/-- The completed staged terminal frame has no symbols in any of the
134 actual owned Paley data banks, including the true alias owners.
This is not a claim about changing the terminal finite control back
to its input state. -/
theorem all_owned_empty (c : DecodedPaleyQueryMachine.Config) : occupancy (cleaned c)=0 := by
  have h := field_empty c
  change FullFieldOwnedDrainMachine.occupancy (cleaned c).field+
    PaleyOuterDrainMachine.actualOuterOccupancy (PaleyOuterDrainMachine.cleaned (fieldCleaned c))=0
  rw [h,outer_cleaned_occupancy]

theorem field_external_unchanged (c : FullFieldMachine.Config) :
    (FullFieldOwnedDrainMachine.cleaned c).mdl.degree=c.mdl.degree ∧
    (FullFieldOwnedDrainMachine.cleaned c).dif.left=c.dif.left ∧
    (FullFieldOwnedDrainMachine.cleaned c).dif.right=c.dif.right := by
  let d := FullFieldOwnedDrainMachine.modulusCleaned c
  have h := FullFieldComparisonDrainMachine.erase_preserves_borrowed FullFieldComparisonDrainMachine.inventory d
  have hl := congrArg (·.2.2.1) h
  have hr := congrArg (·.2.2.2.1) h
  have hm := congrArg (·.2.2.2.2.1) h
  have hd : (FullFieldOwnedDrainMachine.cleaned c).mdl=d.mdl := by
    simpa only [FullFieldOwnedDrainMachine.cleaned,FullFieldComparisonDrainMachine.borrowed] using hm
  have hd' := (FieldModulusBankMachine.erase_preserves_degree_aliases FieldModulusBankMachine.inventory
    (FieldModulusDrainMachine.scanCleaned c.mdl)).1
  have he : (FieldModulusDrainMachine.scanCleaned c.mdl).degree=c.mdl.degree := by
    simp only [FieldModulusDrainMachine.scanCleaned]
  have hdeg : d.mdl.degree=c.mdl.degree := hd'.trans he
  change (FullFieldOwnedDrainMachine.cleaned c).dif.left=d.dif.left at hl
  change (FullFieldOwnedDrainMachine.cleaned c).dif.right=d.dif.right at hr
  have hdl : d.dif.left=c.dif.left := by simp only [d,FullFieldOwnedDrainMachine.modulusCleaned,FullFieldOwnedDrainMachine.squareCleaned]
  have hdr : d.dif.right=c.dif.right := by simp only [d,FullFieldOwnedDrainMachine.modulusCleaned,FullFieldOwnedDrainMachine.squareCleaned]
  exact ⟨(congrArg (·.degree) hd).trans hdeg,hl.trans hdl,hr.trans hdr⟩


theorem cleaned_placeholders (c : DecodedPaleyQueryMachine.Config) (h : PaleyOuterDrainMachine.placeholders c) :
    PaleyOuterDrainMachine.placeholders (cleaned c) := by
  have p := field_external_unchanged c.field
  have hf : PaleyOuterDrainMachine.placeholders (fieldCleaned c) := by
    rcases h with ⟨hL,hR,hd,hl,hr⟩
    exact ⟨hL,hR,p.1.trans hd,p.2.1.trans hl,p.2.2.trans hr⟩
  exact PaleyOuterDrainMachine.cleaned_placeholders _ hf

theorem source_terminal_placeholders (n : ℕ) (d : List Unit) (x y : List Bool) :
    PaleyOuterDrainMachine.placeholders
      (cleaned (DecodedPaleyQueryMachine.run n (DecodedPaleyQueryMachine.start d x y))) :=
  cleaned_placeholders _ (PaleyOuterDrainMachine.source_run_placeholders n _
    (PaleyOuterDrainMachine.source_start_placeholders d x y))

end Patience.Orders.Query.PaleyAllOwnedDrainMachine
