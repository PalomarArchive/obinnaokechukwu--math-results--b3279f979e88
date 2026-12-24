module
public import Patience.ButsonMinorPointResidueAssembly

/-! # Real-difference dyadic bound of Harper's zero-residue component

This is the separate S₂ step: when the rational residue is zero,
the kernel is estimated by truncated real reciprocals, grouped by
the real size of n₁−n₂. The remaining upper bounds must hold for the
actual smooth pairs in short arithmetic progressions. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- Actual pair count with the zero congruence and a closed real distance cap. -/
def minorCloseResiduePairCount (S : Finset ℕ) (r : ℕ) (U : ℝ) : ℕ :=
  ((S ×ˢ S).filter (fun w =>
    (w.1:ZMod r)-(w.2:ZMod r)=0 ∧ |(w.1:ℝ)-(w.2:ℝ)|≤U)).card

theorem minorZeroResidueWeight_le_length (n : ℕ) (e : ℝ) :
    minorZeroResidueWeight n e ≤ (n:ℝ) := by
  unfold minorZeroResidueWeight
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- A large difference belongs to one dyadic annulus; replacing that
annulus by its cumulative cap yields a positive majorant. -/
theorem minorZeroResidueWeight_le_dyadic (n J : ℕ) {U d δ : ℝ} (hU : 0<U)
    (hδ : δ≠0) (hcover : |d|≤(2:ℝ)^J*U) :
    minorZeroResidueWeight n (d*δ) ≤
      (if |d|≤U then (n:ℝ) else 0)+
        ∑ j ∈ Finset.range J, if |d|≤(2:ℝ)^(j+1)*U
          then 1/((2:ℝ)^j*U*|δ|) else 0 := by
  let F (j : ℕ) : ℝ :=
    if |d|≤(2:ℝ)^(j+1)*U then 1/((2:ℝ)^j*U*|δ|) else 0
  have hδ0 : 0 < |δ| := abs_pos.mpr hδ
  have hF (j : ℕ) : 0≤F j := by unfold F; split_ifs <;> positivity
  have hbase : 0≤(if |d|≤U then (n:ℝ) else 0) := by split_ifs <;> positivity
  change minorZeroResidueWeight n (d*δ) ≤
    (if |d|≤U then (n:ℝ) else 0)+∑ j ∈ Finset.range J,F j
  induction J with
  | zero =>
    have h : |d|≤U := by simpa only [pow_zero,one_mul] using hcover
    simpa only [ite_eq_left h,Finset.range_zero,Finset.sum_empty,add_zero] using
      minorZeroResidueWeight_le_length n (d*δ)
  | succ J ih =>
    rw [Finset.sum_range_succ]
    by_cases h : |d|≤(2:ℝ)^J*U
    · exact (ih h).trans (by linarith only [hF J])
    · have ht : 0<(2:ℝ)^J*U := by positivity
      have hdd : 0 < |d| := ht.trans (lt_of_not_ge h)
      have hdn : d≠0 := abs_pos.mp hdd
      have hterm : F J=1/((2:ℝ)^J*U*|δ|) := by simp [F,hcover]
      rw [hterm]
      have hb : 0≤(if |d|≤U then (n:ℝ) else 0)+∑ j ∈ Finset.range J,F j :=
        add_nonneg hbase (Finset.sum_nonneg (fun j _ => hF j))
      apply le_trans _ (by linarith only [hb] : 1/((2:ℝ)^J*U*|δ|) ≤ _)
      rw [minorZeroResidueWeight,ite_eq_right (mul_ne_zero hdn hδ),abs_mul]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_left (by norm_num)
        (mul_pos ht hδ0) (mul_le_mul_of_nonneg_right (le_of_not_ge h) hδ0.le))

/-- Harper's S₂ reduction: one short-distance bucket plus cumulative
dyadic pair counts, on the actual set of candidate right factors.
This includes the diagonal n₁=n₂ with its length contribution. -/
theorem minorCloseResiduePair_weighted_le (S : Finset ℕ) (r n J : ℕ) {U δ : ℝ}
    (hU : 0<U) (hδ : δ≠0) (hcover : ∀ n₁∈S, ∀ n₂∈S,
      |(n₁:ℝ)-(n₂:ℝ)|≤(2:ℝ)^J*U) :
    (∑ n₁ ∈ S,∑ n₂ ∈ S, if (n₁:ZMod r)-(n₂:ZMod r)=0 then
      minorZeroResidueWeight n (((n₁:ℝ)-(n₂:ℝ))*δ) else 0) ≤
      (n:ℝ)*(minorCloseResiduePairCount S r U:ℝ)+
        ∑ j ∈ Finset.range J, (minorCloseResiduePairCount S r ((2:ℝ)^(j+1)*U):ℝ)/
          ((2:ℝ)^j*U*|δ|) := by
  classical
  let P := (S ×ˢ S).filter (fun w => (w.1:ZMod r)-(w.2:ZMod r)=0)
  let d (w : ℕ×ℕ) := (w.1:ℝ)-(w.2:ℝ)
  have hPc (w : ℕ×ℕ) (hw : w∈P) : |d w|≤(2:ℝ)^J*U := by
    have hh := Finset.mem_product.mp (Finset.mem_filter.mp hw).1
    exact hcover w.1 hh.1 w.2 hh.2
  have hCard (V : ℝ) : ((P.filter (fun w => |d w|≤V)).card:ℝ) =
      minorCloseResiduePairCount S r V := by
    simp only [P,d,Finset.filter_filter,minorCloseResiduePairCount,and_comm]
  let b (w : ℕ×ℕ) := if |d w|≤U then (n:ℝ) else 0
  let f (j : ℕ) (w : ℕ×ℕ) :=
    if |d w|≤(2:ℝ)^(j+1)*U then 1/((2:ℝ)^j*U*|δ|) else 0
  have hb : (∑ w ∈ P,b w) = (n:ℝ)*(minorCloseResiduePairCount S r U:ℝ) := by
    simp only [b,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hCard,mul_comm]
  have hf (j : ℕ) : (∑ w ∈ P,f j w) =
      (minorCloseResiduePairCount S r ((2:ℝ)^(j+1)*U):ℝ)/((2:ℝ)^j*U*|δ|) := by
    simp only [f,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hCard,div_eq_mul_inv,one_mul]
  let ψ (w : ℕ×ℕ) := if (w.1:ZMod r)-(w.2:ZMod r)=0 then
    minorZeroResidueWeight n (d w*δ) else 0
  change (∑ n₁ ∈ S,∑ n₂ ∈ S,ψ (n₁,n₂)) ≤ _
  rw [← Finset.sum_product]
  change (∑ w ∈ S ×ˢ S, if (w.1:ZMod r)-(w.2:ZMod r)=0 then
    minorZeroResidueWeight n (d w*δ) else 0) ≤ _
  rw [← Finset.sum_filter]
  change (∑ w ∈ P,minorZeroResidueWeight n (d w*δ)) ≤ _
  calc
    _ ≤ ∑ w ∈ P, (b w+∑ j ∈ range J,f j w) :=
      Finset.sum_le_sum (fun w hw => minorZeroResidueWeight_le_dyadic n J hU hδ (hPc w hw))
    _ = _ := by
      rw [Finset.sum_add_distrib,hb,Finset.sum_comm]
      simp only [hf]

end
end Patience.Sharp
