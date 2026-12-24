module
public import Patience.OrdersPaleyOuterDrainAliases

/-! # Outer-owned physical Paley data grows by at most one per step
The three FullField views outward alias its degree and two operand
banks. We track those three lengths only, not the internal field
scratch. The decoder transitions consume/modify their actual owned
banks and the matching degree-copy owner through a static alias.
-/
@[expose] public section
namespace Patience.Orders.Query.PaleyOuterDrainMachine

open Patience.Orders.FieldSearch

def exposedFieldOccupancy (c : FullFieldMachine.Config) : ℕ :=
  c.mdl.degree.length+c.dif.left.length+c.dif.right.length

theorem modulus_degree_nonincreasing (c : CountedModulusMachine.Config) :
    (CountedModulusMachine.step c).degree.length ≤ c.degree.length := by
  generalize hp : c.phase=p
  cases p <;> simp only [CountedModulusMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp_all [CountedModulusMachine.setCandidate,CountedModulusMachine.iterWrite]

theorem same_operand_step (c : TernarySameMachine.Config) :
    (TernarySameMachine.step c).left.length+(TernarySameMachine.step c).right.length ≤
      c.left.length+c.right.length+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [TernarySameMachine.step,hp]
  all_goals try split
  all_goals simp_all
  all_goals omega

theorem difference_operand_step (c : TernaryDifferenceMachine.Config) :
    (TernaryDifferenceMachine.step c).left.length+(TernaryDifferenceMachine.step c).right.length ≤
      c.left.length+c.right.length+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [TernaryDifferenceMachine.step,hp]
  all_goals try split
  all_goals simp_all
  all_goals omega

theorem exposed_field_step (c : FullFieldMachine.Config) :
    exposedFieldOccupancy (FullFieldMachine.step c) ≤ exposedFieldOccupancy c+1 := by
  have hm := modulus_degree_nonincreasing c.mdl
  have hs := same_operand_step (FullFieldMachine.sameView c)
  have hd := difference_operand_step c.dif
  generalize hp : c.phase=p
  cases p <;> simp only [FullFieldMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp_all [exposedFieldOccupancy,FullFieldMachine.sameView,FullFieldMachine.sameWrite,
    FullFieldMachine.squareWrite,CountedModulusMachine.setCandidate]
  all_goals omega

def ownedDecoder (c : PaleyAddressDecodeMachine.Config) : ℕ :=
  c.input.length+PaleyDecoderDrainMachine.divisionOccupancy c.div+c.work.length+c.out.length

def fanoutOccupancy (c : StackFanoutMachine.Config Unit) : ℕ :=
  c.source.length+c.scratch.length+c.copyA.length+c.copyB.length

theorem owned_decoder_split (c : PaleyAddressDecodeMachine.Config) :
    PaleyDecoderDrainMachine.occupancy c=ownedDecoder c+c.count.length := by
  unfold PaleyDecoderDrainMachine.occupancy ownedDecoder
  omega

theorem actual_outer_split (c : Body) :
    actualOuterOccupancy c=ownedDecoder c.left+ownedDecoder c.right+fanoutOccupancy c.degree+c.out.length := by
  unfold actualOuterOccupancy fanoutOccupancy
  rw [owned_decoder_split c.left,owned_decoder_split c.right]
  omega

theorem fanout_step_occupancy (c : StackFanoutMachine.Config Unit) :
    fanoutOccupancy (StackFanoutMachine.step c) ≤ fanoutOccupancy c+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [StackFanoutMachine.step,hp]
  all_goals try split
  all_goals simp_all [fanoutOccupancy]
  all_goals omega

theorem decoder_write_occupancy (l : Bool) (c : Body) :
    actualOuterOccupancy (DecodedPaleyQueryMachine.decoderWrite l c
        (PaleyAddressDecodeMachine.step (DecodedPaleyQueryMachine.decoderView l c))) ≤
      actualOuterOccupancy c+1 := by
  have h := PaleyDecoderDrainMachine.decoder_occupancy_step (DecodedPaleyQueryMachine.decoderView l c)
  rw [owned_decoder_split,owned_decoder_split] at h
  cases l
  all_goals
    simp [actual_outer_split,DecodedPaleyQueryMachine.decoderWrite,DecodedPaleyQueryMachine.decoderView,
      fanoutOccupancy,ownedDecoder] at h ⊢
  all_goals omega

theorem field_write_occupancy (c : Body) :
    actualOuterOccupancy (DecodedPaleyQueryMachine.fieldWrite c
        (FullFieldMachine.step (DecodedPaleyQueryMachine.fieldView c))) ≤ actualOuterOccupancy c+1 := by
  have h := exposed_field_step (DecodedPaleyQueryMachine.fieldView c)
  simp only [actual_outer_split,DecodedPaleyQueryMachine.fieldWrite,DecodedPaleyQueryMachine.fieldView,
    fanoutOccupancy,ownedDecoder,exposedFieldOccupancy] at *
  omega

theorem outer_occupancy_step (c : Body) :
    actualOuterOccupancy (DecodedPaleyQueryMachine.step c) ≤ actualOuterOccupancy c+1 := by
  have hl := decoder_write_occupancy true c
  have hr := decoder_write_occupancy false c
  have hf := field_write_occupancy c
  have hd := fanout_step_occupancy c.degree
  generalize hp : c.phase=p
  cases p <;> simp only [DecodedPaleyQueryMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp_all [actual_outer_split]
  all_goals omega

theorem outer_occupancy_run (n : ℕ) (c : Body) :
    actualOuterOccupancy (DecodedPaleyQueryMachine.run n c) ≤ actualOuterOccupancy c+n := by
  induction n generalizing c with
  | zero => simp only [DecodedPaleyQueryMachine.run,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    rw [DecodedPaleyQueryMachine.run]
    have h := ih (DecodedPaleyQueryMachine.step c)
    have hs := outer_occupancy_step c
    omega

theorem outer_start_occupancy (ds : List Unit) (xs ys : List Bool) :
    actualOuterOccupancy (DecodedPaleyQueryMachine.start ds xs ys)=ds.length+xs.length+ys.length := by
  simp [actual_outer_split,DecodedPaleyQueryMachine.start,StackFanoutMachine.start,
    PaleyAddressDecodeMachine.start,ownedDecoder,fanoutOccupancy,PaleyDecoderDrainMachine.divisionOccupancy,
    PaleyDecoderDrainMachine.innerOccupancy,Patience.Orders.Binary.DivisionMachine.start,
    Patience.Orders.Binary.DivisionMachine.cleanInner]
  omega

/-- The actual 31-bank outer cleanup is bounded by the original physical
input length plus preceding query transitions plus 33 observation/handoff
steps. It preserves the inner FullField scratch and is not a full reset. -/
theorem cleanup_bounded_by_query_steps (n : ℕ) (d : List Unit) (xs ys : List Bool) :
    let c := DecodedPaleyQueryMachine.run n (DecodedPaleyQueryMachine.start d xs ys)
    ∃ k≤d.length+xs.length+ys.length+n+33, run k (start c)=⟨.done,cleaned c⟩ ∧ placeholders (cleaned c) := by
  let c := DecodedPaleyQueryMachine.run n (DecodedPaleyQueryMachine.start d xs ys)
  obtain ⟨k,hk,h⟩ := cleanup_after_source_run n d xs ys
  have hOcc := outer_occupancy_run n (DecodedPaleyQueryMachine.start d xs ys)
  rw [outer_start_occupancy] at hOcc
  exact ⟨k,by omega,h⟩

end Patience.Orders.Query.PaleyOuterDrainMachine
