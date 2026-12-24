module
public import Patience.ButsonMinorPointAPPrefix

/-! # Exact right-factor cutoff in Harper's pair assembly

This bound keeps the cutoff X/U in every actual progression, as
required by the published §3 quantitative bound. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- With the exact Harper threshold and actual shell right set,
the true paired geometric cap is bounded by actual arithmetic
progressions with the literal upper cutoff X/U. The positive-distance split is only used when δ≠0. -/
theorem minorHarper_shell_pair_le_exact_ap (X j n J : ℕ) {a q p : ℕ} {y δ V : ℝ}
    (hq : 0<q) (hp : p.Prime) (ha : a.Coprime q) (hy : 0<y) (hpy : (p:ℝ)≤y)
    (hδ : δ≠0) (hV : 0<V)
    (hJ : (X:ℝ)/((2:ℝ)^j*(q:ℝ)*(2*(1+|δ*(X:ℝ)|))*y)≤(2:ℝ)^J*V) :
    let U := (2:ℝ)^j*(q:ℝ)*(2*(1+|δ*(X:ℝ)|))*y
    let S := minorShellRight X y U p
    let Y := ⌊(X:ℝ)/U⌋₊
    let r := minorPhaseDen q p
    letI : NeZero r := ⟨(minorPhase_reduce hq hp ha 0).1.ne'⟩
    (∑ n₁ ∈ S, ∑ n₂ ∈ S,
      minorGeometricCap n (((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*((a:ℝ)/(q:ℝ)+δ))) ≤
        (minorAPResidueEnvelope S Y r y:ℝ)*(4*(r:ℝ)*(1+log (r:ℝ))) +
          ((n:ℝ)*(minorAPCloseEnvelope S Y r y V:ℝ) +
            ∑ k ∈ range J, (minorAPCloseEnvelope S Y r y ((2:ℝ)^(k+1)*V):ℝ)/
              ((2:ℝ)^k*V*|(p:ℝ)*δ|)) := by
  classical
  dsimp only
  let U := (2:ℝ)^j*(q:ℝ)*(2*(1+|δ*(X:ℝ)|))*y
  let S := minorShellRight X y U p
  let Y := ⌊(X:ℝ)/U⌋₊
  let r := minorPhaseDen q p
  let _ : NeZero r := ⟨(minorPhase_reduce hq hp ha 0).1.ne'⟩
  have hS : S⊆friables Y y := minorShellRight_subset_true_cutoff X y U p
  have hn (m : ℕ) (hm : m∈S) : (m:ℝ)≤(X:ℝ)/U := (Finset.mem_filter.mp hm).2.1
  have hphase (n₁ : ℕ) (hn₁ : n₁∈S) (n₂ : ℕ) (hn₂ : n₂∈S) :
      |((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*δ|≤1/(2*(q:ℝ)) :=
    minorDyadicPhase_error (j:=j) (by positivity) hy hq hpy (hn n₁ hn₁) (hn n₂ hn₂)
  have hpair (b : ZMod r) (hb : b≠0) :
      (minorResiduePairCount S r b:ℝ)≤(minorAPResidueEnvelope S Y r y:ℝ) := by
    exact_mod_cast (minorResiduePairCount_le_AP S Y r y b hS).trans
      (Finset.le_sup (s := Finset.univ.erase (0:ZMod r)) (f := fun b : ZMod r =>
        ∑ m ∈ S, (minorSmoothProgression Y y 0 Y ((m:ZMod r)+b).val r).card)
        (Finset.mem_erase.mpr ⟨hb,Finset.mem_univ b⟩))
  have hcover (n₁ : ℕ) (hn₁ : n₁∈S) (n₂ : ℕ) (hn₂ : n₂∈S) :
      |(n₁:ℝ)-(n₂:ℝ)|≤(2:ℝ)^J*V := by
    have ha₁ : (0:ℝ)≤n₁ := by positivity
    have ha₂ : (0:ℝ)≤n₂ := by positivity
    have hh : |(n₁:ℝ)-(n₂:ℝ)|≤(X:ℝ)/U := by
      rw [abs_le]
      constructor <;> linarith only [hn n₁ hn₁,hn n₂ hn₂,ha₁,ha₂]
    exact hh.trans hJ
  have hp0 : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
  have hδ' : (p:ℝ)*δ≠0 := mul_ne_zero hp0 hδ
  have hmain := minorGeometricPair_split (n:=n) S hq hp ha
    (show (0:ℝ)≤(minorAPResidueEnvelope S Y r y:ℝ) by positivity) hphase hpair
  apply hmain.trans
  apply add_le_add_right
  have hz := minorCloseResiduePair_weighted_le S r n J hV hδ' hcover
  simp only [← mul_assoc] at hz
  refine hz.trans ?_
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    change (minorCloseResiduePairCount S r V:ℝ) ≤ (minorAPCloseEnvelope S Y r y V:ℝ)
    unfold minorAPCloseEnvelope
    exact_mod_cast minorCloseResiduePairCount_le_AP S Y r y V hS
  · apply Finset.sum_le_sum
    intro k _
    apply div_le_div_of_nonneg_right _ (by positivity)
    let W := (2:ℝ)^(k+1)*V
    change (minorCloseResiduePairCount S r W:ℝ) ≤ (minorAPCloseEnvelope S Y r y W:ℝ)
    unfold minorAPCloseEnvelope
    exact_mod_cast minorCloseResiduePairCount_le_AP S Y r y W hS

/-- The source's length-only zero-residue treatment, used for the
near phase and valid also when the phase error is identically zero. -/
theorem minorZeroResidue_weighted_le_actual_count (S : Finset ℕ) (r n : ℕ)
    [NeZero r] (δ : ℝ) :
    (∑ n₁ ∈ S, ∑ n₂ ∈ S, if (n₁:ZMod r)-(n₂:ZMod r)=0 then
      minorZeroResidueWeight n (((n₁:ℝ)-(n₂:ℝ))*δ) else 0) ≤
      (n:ℝ)*(minorResiduePairCount S r 0:ℝ) := by
  classical
  let f (b : ZMod r) : ℝ := if b=0 then (n:ℝ) else 0
  calc
    _ ≤ ∑ n₁ ∈ S, ∑ n₂ ∈ S, f ((n₁:ZMod r)-(n₂:ZMod r)) := by
      apply Finset.sum_le_sum
      intro n₁ _
      apply Finset.sum_le_sum
      intro n₂ _
      simp only [f]
      split_ifs
      · exact minorZeroResidueWeight_le_length _ _
      · exact le_rfl
    _ = ∑ b : ZMod r, (minorResiduePairCount S r b:ℝ)*f b :=
      (minorResiduePairCount_sum S r f).symm
    _ = _ := by simp [f,mul_comm]

/-- Harper's near case uses the completed integer interval length
as the zero-residue bound. The AP count retains the exact X/U
cutoff and the statement remains valid at δ=0. -/
theorem minorHarper_shell_near_pair_le_exact_ap (X j n : ℕ) {a q p : ℕ} {y δ : ℝ}
    (hq : 0<q) (hp : p.Prime) (ha : a.Coprime q) (hy : 0<y) (hpy : (p:ℝ)≤y) :
    let U := (2:ℝ)^j*(q:ℝ)*(2*(1+|δ*(X:ℝ)|))*y
    let S := minorShellRight X y U p
    let Y := ⌊(X:ℝ)/U⌋₊
    let r := minorPhaseDen q p
    letI : NeZero r := ⟨(minorPhase_reduce hq hp ha 0).1.ne'⟩
    (∑ n₁ ∈ S, ∑ n₂ ∈ S,
      minorGeometricCap n (((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*((a:ℝ)/(q:ℝ)+δ))) ≤
        (minorAPResidueEnvelope S Y r y:ℝ)*(4*(r:ℝ)*(1+log (r:ℝ))) +
          (n:ℝ) * ∑ m ∈ S, ((minorSmoothProgression Y y 0 Y (m%r) r).card:ℝ) := by
  classical
  dsimp only
  let U := (2:ℝ)^j*(q:ℝ)*(2*(1+|δ*(X:ℝ)|))*y
  let S := minorShellRight X y U p
  let Y := ⌊(X:ℝ)/U⌋₊
  let r := minorPhaseDen q p
  let _ : NeZero r := ⟨(minorPhase_reduce hq hp ha 0).1.ne'⟩
  have hS : S⊆friables Y y := minorShellRight_subset_true_cutoff X y U p
  have hn (m : ℕ) (hm : m∈S) : (m:ℝ)≤(X:ℝ)/U := (Finset.mem_filter.mp hm).2.1
  have hphase (n₁ : ℕ) (hn₁ : n₁∈S) (n₂ : ℕ) (hn₂ : n₂∈S) :
      |((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*δ|≤1/(2*(q:ℝ)) :=
    minorDyadicPhase_error (j:=j) (by positivity) hy hq hpy (hn n₁ hn₁) (hn n₂ hn₂)
  have hpair (b : ZMod r) (hb : b≠0) :
      (minorResiduePairCount S r b:ℝ)≤(minorAPResidueEnvelope S Y r y:ℝ) := by
    exact_mod_cast (minorResiduePairCount_le_AP S Y r y b hS).trans
      (Finset.le_sup (s := Finset.univ.erase (0:ZMod r)) (f := fun b : ZMod r =>
        ∑ m ∈ S, (minorSmoothProgression Y y 0 Y ((m:ZMod r)+b).val r).card)
        (Finset.mem_erase.mpr ⟨hb,Finset.mem_univ b⟩))
  have hmain := minorGeometricPair_split (n:=n) S hq hp ha
    (show (0:ℝ)≤(minorAPResidueEnvelope S Y r y:ℝ) by positivity) hphase hpair
  apply hmain.trans
  apply add_le_add_right
  have hz := minorZeroResidue_weighted_le_actual_count S r n ((p:ℝ)*δ)
  simp only [← mul_assoc] at hz
  refine hz.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change (minorResiduePairCount S r 0:ℝ) ≤
    ∑ m ∈ S, ((minorSmoothProgression Y y 0 Y (m%r) r).card:ℝ)
  have hb : minorResiduePairCount S r 0 ≤
      ∑ m ∈ S, (minorSmoothProgression Y y 0 Y (m%r) r).card := by
    simpa only [add_zero,ZMod.val_natCast] using minorResiduePairCount_le_AP S Y r y 0 hS
  exact_mod_cast hb


end
end Patience.Sharp
