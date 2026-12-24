module
public import Patience.ButsonMinorPointResidue

/-! # The completed residue split of Harper's paired geometric cap

The offzero component is exactly the nonzero-residue harmonic
estimate after permutation by the coprime coefficient. The
zero component retains the real difference and its unwrapped
perturbation, for the different estimate in source S₂. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private def unitLeftEquiv {r : ℕ} (u : (ZMod r)ˣ) : ZMod r ≃ ZMod r where
  toFun x := (u:ZMod r)*x
  invFun x := ((u⁻¹: (ZMod r)ˣ):ZMod r)*x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

/-- The coprime numerator permutes the genuine nonzero residues; the
source S₁ bound is therefore unaffected by that multiplier. -/
theorem minorOffResiduePair_mul_weighted_le (S : Finset ℕ) {r b : ℕ} (hr : 0<r) [NeZero r]
    (hb : b.Coprime r) {A : ℝ} (hA : 0≤A)
    (hpair : ∀ c : ZMod r, c≠0 → (minorResiduePairCount S r c:ℝ)≤A) :
    (∑ n₁ ∈ S, ∑ n₂ ∈ S, minorOffResidueWeight r
      ((b:ZMod r)*((n₁:ZMod r)-(n₂:ZMod r)))) ≤
      A*(4*(r:ℝ)*(1+log (r:ℝ))) := by
  let w (x : ZMod r) := minorOffResidueWeight r x
  let f (x : ZMod r) := w ((b:ZMod r)*x)
  change (∑ n₁ ∈ S, ∑ n₂ ∈ S,f ((n₁:ZMod r)-(n₂:ZMod r))) ≤ _
  rw [← minorResiduePairCount_sum S r f]
  calc
    _ ≤ ∑ x : ZMod r, A*f x := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x=0
      · simp [hx,f,w,minorOffResidueWeight]
      · apply mul_le_mul_of_nonneg_right (hpair x hx)
        unfold f w minorOffResidueWeight
        split_ifs <;> positivity
    _ = A*(∑ x : ZMod r, w x) := by
      rw [← Finset.mul_sum]
      congr 1
      let u := ZMod.unitOfCoprime b hb
      simpa only [unitLeftEquiv,Equiv.coe_fn_mk,u,ZMod.coe_unitOfCoprime,f] using
        (unitLeftEquiv u).sum_comp w
    _ ≤ _ := mul_le_mul_of_nonneg_left (minorOffResidueWeight_summation hr) hA

/-- The zero-residue weight is a real unwrapped reciprocal in the
true difference perturbation, with the length convention at zero. -/
def minorZeroResidueWeight (n : ℕ) (e : ℝ) : ℝ :=
  if e=0 then n else min (n:ℝ) (1/|e|)

/-- Exact input and output of the source paired residue split.
Given bounds on the *actual* offzero congruence fibers, the S₁ part
has its harmonic bound; the S₂ part remains the genuine weighted
sum over zero-residue pairs. -/
theorem minorGeometricPair_split (S : Finset ℕ) {a q p n : ℕ}
    (hq : 0<q) (hp : p.Prime) (ha : a.Coprime q)
    {δ A : ℝ} (hA : 0≤A)
    (he : ∀ n₁∈S, ∀ n₂∈S, |((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*δ|≤1/(2*(q:ℝ)))
    (hpair : ∀ c : ZMod (minorPhaseDen q p), c≠0 →
      (minorResiduePairCount S (minorPhaseDen q p) c:ℝ)≤A) :
    let r := minorPhaseDen q p
    (∑ n₁ ∈ S, ∑ n₂ ∈ S, minorGeometricCap n (((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*((a:ℝ)/q+δ))) ≤
      A*(4*(r:ℝ)*(1+log (r:ℝ))) +
        ∑ n₁ ∈ S, ∑ n₂ ∈ S, if (n₁:ZMod r)-(n₂:ZMod r)=0 then
          minorZeroResidueWeight n (((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*δ) else 0 := by
  classical
  let r := minorPhaseDen q p
  let b := minorPhaseNum a q p
  obtain ⟨hr,hrq,hb,_⟩ := minorPhase_reduce hq hp ha 0
  let _ : NeZero r := ⟨hr.ne'⟩
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hqr : (r:ℝ)≤q := by exact_mod_cast hrq
  let off (n₁ n₂ : ℕ) := minorOffResidueWeight r ((b:ZMod r)*((n₁:ZMod r)-(n₂:ZMod r)))
  let diag (n₁ n₂ : ℕ) := if (n₁:ZMod r)-(n₂:ZMod r)=0 then
    minorZeroResidueWeight n (((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*δ) else 0
  calc
    _ ≤ ∑ n₁ ∈ S, ∑ n₂ ∈ S, (off n₁ n₂ + diag n₁ n₂) := by
      apply Finset.sum_le_sum
      intro n₁ hn₁
      apply Finset.sum_le_sum
      intro n₂ hn₂
      let z : ℤ := (n₁:ℤ)-(n₂:ℤ)
      let e := ((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*δ
      have heq : (z:ℝ)=(n₁:ℝ)-(n₂:ℝ) := by simp [z]
      have hξ : ((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*((a:ℝ)/q+δ)=
          (z:ℝ)*(p:ℝ)*((a:ℝ)/(q:ℝ))+e := by dsimp [e]; rw [heq]; ring
      have hrc : ((z*(b:ℤ):ℤ):ZMod r) = (b:ZMod r)*((n₁:ZMod r)-(n₂:ZMod r)) := by
        dsimp [z]; push_cast; ring
      have hzd : (z:ZMod r)=(n₁:ZMod r)-(n₂:ZMod r) := by simp [z]
      rw [hξ]
      by_cases hz : (r:ℤ)∣z
      · have hx : (n₁:ZMod r)-(n₂:ZMod r)=0 := hzd ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd z r).2 hz
        have hc := (minorPhase_pairCap (n:=n) hq hp ha z e (he n₁ hn₁ n₂ hn₂)).1 hz
        simpa only [off,diag,hx,mul_zero,minorOffResidueWeight,ite_true,zero_add,
          minorZeroResidueWeight] using le_of_eq hc
      · have hx : (n₁:ZMod r)-(n₂:ZMod r)≠0 := by
          rw [← hzd]
          exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd z r).1 hz
        have hm := (minorPhase_reduce hq hp ha z).2.2.2
        change (z:ℝ)*(p:ℝ)*((a:ℝ)/(q:ℝ)) = ((z:ℝ)*(b:ℝ))/(r:ℝ) at hm
        rw [hm]
        have hzb := mt (minorPhase_zero_divides hq hp ha z).1 hz
        have hzb' : ((z*(b:ℤ):ℤ):ZMod r)≠0 :=
          mt (ZMod.intCast_zmod_eq_zero_iff_dvd (z*(b:ℤ)) r).1 hzb
        have her : |e|≤1/(2*(r:ℝ)) :=
          (he n₁ hn₁ n₂ hn₂).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
        have hh := minorPhase_geometricCap_offzero (n:=n) hr (z*(b:ℤ)) hzb her
        rw [show (((z*(b:ℤ)):ℤ):ℝ) = (z:ℝ)*(b:ℝ) by simp] at hh
        simp only [off,diag,ite_eq_right hx,add_zero,← hrc,minorOffResidueWeight,ite_eq_right hzb']
        exact hh.trans (min_le_right _ _)
    _ = (∑ n₁ ∈ S, ∑ n₂ ∈ S, off n₁ n₂) + ∑ n₁ ∈ S, ∑ n₂ ∈ S, diag n₁ n₂ := by
      simp only [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add_left (minorOffResiduePair_mul_weighted_le S hr hb hA hpair) _

end
end Patience.Sharp
