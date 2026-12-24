module
public import Patience.ButsonMinorPointClosePairs
public import Patience.ButsonMinorPointAPGcd

/-! # Actual Harper pair fibers as progressions

For the rational and close-difference pieces in Harper §3, fixing
one argument in a smooth pair fixes the residue of the other.
This bridges the actual finite pair fibers and actual interval counts,
without a density assertion. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

private theorem pair_modEq {r : ℕ} [NeZero r] {n m : ℕ} {b : ZMod r}
    (he : (n:ZMod r)-(m:ZMod r)=b) : n ≡ ((m:ZMod r)+b).val [MOD r] := by
  apply (ZMod.natCast_eq_natCast_iff ..).1
  rw [ZMod.natCast_zmod_val, ← he]
  ring

/-- Full residue pairs are bounded by a sum of the actual single
progression counts from fixing the second coordinate. -/
theorem minorResiduePairCount_le_AP (S : Finset ℕ) (X r : ℕ) [NeZero r]
    (y : ℝ) (b : ZMod r) (hS : S⊆friables X y) :
    minorResiduePairCount S r b ≤
      ∑ m ∈ S, (minorSmoothProgression X y 0 X ((m:ZMod r)+b).val r).card := by
  classical
  let P (w : ℕ×ℕ) : Prop := (w.1:ZMod r)-(w.2:ZMod r)=b
  have he : minorResiduePairCount S r b = ∑ w ∈ S ×ˢ S, (if P w then (1:ℕ) else 0) := by
    rw [← Finset.sum_filter]
    simp [minorResiduePairCount,P]
  rw [he,Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro m _
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hnS,hr⟩ := Finset.mem_filter.mp hn
  have hns := hS hnS
  refine Finset.mem_filter.mpr ⟨hns,by positivity,?_ ,pair_modEq hr⟩
  simpa using (show (n:ℝ)≤X from by exact_mod_cast (mem_friables_iff.mp hns).1)

/-- Close pairs belong to the actual short interval [m−U,m+U]
in the residue of m. This supplies the input to Harper’s short
progression bound for the true zero-residue component. -/
theorem minorCloseResiduePairCount_le_AP (S : Finset ℕ) (X r : ℕ) [NeZero r]
    (y U : ℝ) (hS : S⊆friables X y) :
    minorCloseResiduePairCount S r U ≤
      ∑ m ∈ S, (minorSmoothProgression X y ((m:ℝ)-U) (2*U) (m%r) r).card := by
  classical
  let P (w : ℕ×ℕ) : Prop :=
    (w.1:ZMod r)-(w.2:ZMod r)=0 ∧ |(w.1:ℝ)-(w.2:ℝ)|≤U
  have he : minorCloseResiduePairCount S r U =
      ∑ w ∈ S ×ˢ S, (if P w then (1:ℕ) else 0) := by
    rw [← Finset.sum_filter]
    simp [minorCloseResiduePairCount,P]
  rw [he,Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro m _
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hnS,hr,hd⟩ := Finset.mem_filter.mp hn
  have ⟨h₁,h₂⟩ : -U≤(n:ℝ)-(m:ℝ) ∧ (n:ℝ)-(m:ℝ)≤U := abs_le.mp hd
  have hmod : n ≡ m%r [MOD r] := by
    have he' := pair_modEq hr
    simpa only [add_zero,ZMod.val_natCast] using he'
  exact Finset.mem_filter.mpr ⟨hS hnS,by linarith,by linarith,hmod⟩

end
end Patience.Sharp
