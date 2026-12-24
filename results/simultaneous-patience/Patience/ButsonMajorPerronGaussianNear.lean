module
public import Patience.ButsonMajorPerronGaussianSum
public import Patience.ButsonMajorPerronTruncation

/-! # Source smooth majorant for the weighted near-cutoff mass -/

@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

/-- The actual weighted mass in the logarithmic window is dominated
by the exact HT Lemma 9 Gaussian smoothing at Z=1/r. -/
theorem smoothPerronNearMass_le_gaussian {x a Z : ℝ}
    (hx : 0<x) (ha : 0<a) (ha₁ : a≤1) (hZ : 1≤Z) (y : ℝ) :
    x^a*smoothPerronNearMass x y a Z⁻¹ ≤
      exp (3/2:ℝ)*smoothPerronGaussianMass x y Z := by
  let N := Nat.factoredNumbers (saddlePrimes y)
  let u (n : N) := log (x/(n.val:ℝ))
  let f (n : N) := if |u n|≤Z⁻¹ then (n.val:ℝ)^(-a) else 0
  let g (n : N) := exp (-(Z*u n)^2/2)
  have hZ₀ : 0<Z := zero_lt_one.trans_le hZ
  have hn (n : N) : (0:ℝ)<n.val := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.mem_factoredNumbers.mp n.property).1
  have hxg (n : N) : x^a*(n.val:ℝ)^(-a)=exp (a*u n) := by
    rw [rpow_def_of_pos hx,rpow_def_of_pos (hn n),← exp_add]
    unfold u
    rw [log_div hx.ne' (hn n).ne']
    congr 1
    ring
  have hf : Summable f := (hasSum_friableRealZeta y ha).summable.of_nonneg_of_le
    (fun n => by unfold f; split_ifs <;> positivity)
    (fun n => by unfold f; split_ifs <;> (first | exact le_rfl | positivity))
  have hg₀ (n : N) : 0≤g n := (exp_pos _).le
  have hgB (n : N) : g n ≤ (exp (a^2/(2*Z^2))*x^a)*(n.val:ℝ)^(-a) := by
    rw [mul_assoc,hxg,← exp_add]
    unfold g
    apply exp_le_exp.mpr
    have h : 0≤(Z*u n+a/Z)^2 := sq_nonneg _
    have h' : (Z*u n+a/Z)^2 = (Z*u n)^2+2*(a*u n)+a^2/Z^2 := by field_simp; ring
    rw [h'] at h
    linarith only [h,show a^2/(2*Z^2)=a^2/Z^2/2 by ring]
  have hg : Summable g := ((hasSum_friableRealZeta y ha).summable.mul_left
    (exp (a^2/(2*Z^2))*x^a)).of_nonneg_of_le hg₀ hgB
  have hpoint (n : N) : x^a*f n ≤ exp (3/2:ℝ)*g n := by
    unfold f
    split_ifs with h
    · rw [hxg]
      unfold g
      rw [← exp_add]
      apply exp_le_exp.mpr
      have hU : |Z*u n|≤1 := by
        rw [abs_mul,abs_of_pos hZ₀]
        exact (mul_le_mul_of_nonneg_left h hZ₀.le).trans_eq (mul_inv_cancel₀ hZ₀.ne')
      have hSq : (Z*u n)^2≤1 := by
        rw [← sq_abs]
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hU 2
      have hU₁ : u n≤1 := (le_abs_self _).trans (h.trans ((inv_le_one₀ hZ₀).mpr hZ))
      have hProd : a*u n≤1 := (mul_le_mul_of_nonneg_left hU₁ ha.le).trans (by simpa using ha₁)
      linarith
    · rw [mul_zero]
      positivity
  change x^a*(∑' n, f n) ≤ exp (3/2:ℝ)*(∑' n, g n)
  rw [← hf.tsum_mul_left,← hg.tsum_mul_left]
  exact (hf.mul_left _).tsum_le_tsum hpoint (hg.mul_left _)

end
end Patience.Sharp
