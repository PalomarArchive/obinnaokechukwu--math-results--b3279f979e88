module
public import Patience.ButsonMajorPerronKernel
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # The branch and derivatives in the source Perron Taylor calculation

The logarithm of the finite Euler product is the sum of the principal
factor logarithms, not the principal logarithm of the whole product.
On the positive half-plane each factor lies in the right half-plane. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Complex
noncomputable section

/-- Actual branch of the log of the finite Euler product. -/
def smoothPerronLog (y : ℝ) (z : ℂ) : ℂ :=
  ∑ p ∈ saddlePrimes y, -Complex.log (1-smoothPerronGeo p z)

private theorem smoothPerron_factor_slit {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0<z.re) :
    1-smoothPerronGeo p z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  apply Or.inl
  simp only [Complex.sub_re,Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt (smoothPerronGeo_norm_lt_one hp hz))

theorem smoothPerronLog_exp (y : ℝ) {z : ℂ} (hz : 0<z.re) :
    Complex.exp (smoothPerronLog y z) = smoothPerronEuler y z := by
  rw [smoothPerronLog,Complex.exp_sum,smoothPerronEuler]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Complex.exp_neg,Complex.exp_log (Complex.slitPlane_ne_zero
    (smoothPerron_factor_slit (mem_saddlePrimes.mp hp).1 hz))]

private theorem smoothPerron_geo_diff (p : ℕ) (z : ℂ) :
    HasDerivAt (smoothPerronGeo p) (-(Real.log (p:ℝ):ℂ)*smoothPerronGeo p z) z := by
  have h : HasDerivAt (fun w : ℂ => -w*(Real.log (p:ℝ):ℂ)) (-(Real.log (p:ℝ):ℂ)) z := by
    simpa using ((hasDerivAt_id z).neg.mul_const (Real.log (p:ℝ):ℂ))
  rw [mul_comm (-(Real.log (p:ℝ):ℂ))]
  exact h.cexp

private theorem smoothPerron_denom_diff (p : ℕ) (z : ℂ) :
    HasDerivAt (fun w => 1-smoothPerronGeo p w)
      (-( -(Real.log (p:ℝ):ℂ)*smoothPerronGeo p z)) z := by
  have h := (hasDerivAt_const z (1:ℂ)).sub (smoothPerron_geo_diff p z)
  convert h using 1
  exact (zero_sub _).symm

theorem smoothPerronLog_hasDerivAt (y : ℝ) {z : ℂ} (hz : 0<z.re) :
    HasDerivAt (smoothPerronLog y) (smoothPerronLogSlope y z) z := by
  unfold smoothPerronLog smoothPerronLogSlope
  apply HasDerivAt.fun_sum
  intro p hp
  have hs := smoothPerron_factor_slit (mem_saddlePrimes.mp hp).1 hz
  have h := ((Complex.hasDerivAt_log hs).comp z (smoothPerron_denom_diff p z)).neg
  convert h using 1
  · rfl
  · simp only [div_eq_mul_inv,neg_mul,neg_neg]
    ring

/-- Third logarithmic derivative (negative third cumulant). -/
def smoothPerronLogThird (y : ℝ) (z : ℂ) : ℂ :=
  ∑ p ∈ saddlePrimes y, (let r := smoothPerronGeo p z;
    -((Real.log (p:ℝ):ℂ)^3) * r * (1+r) / (1-r)^3)

/-- Fourth logarithmic derivative (positive fourth cumulant at real z). -/
def smoothPerronLogFourth (y : ℝ) (z : ℂ) : ℂ :=
  ∑ p ∈ saddlePrimes y,
    let r := smoothPerronGeo p z
    (Real.log (p:ℝ):ℂ)^4*r*(1+4*r+r^2)/(1-r)^4

theorem smoothPerronLogCurvature_hasDerivAt (y : ℝ) {z : ℂ} (hz : 0<z.re) :
    HasDerivAt (smoothPerronLogCurvature y) (smoothPerronLogThird y z) z := by
  unfold smoothPerronLogCurvature smoothPerronLogThird
  apply HasDerivAt.fun_sum
  intro p hp
  let r := smoothPerronGeo p z
  let L := (Real.log (p:ℝ):ℂ)
  have hn : 1-r ≠ 0 := Complex.slitPlane_ne_zero
    (smoothPerron_factor_slit (mem_saddlePrimes.mp hp).1 hz)
  have h := ((smoothPerron_geo_diff p z).const_mul (L^2)).div
    ((smoothPerron_denom_diff p z).pow 2) (pow_ne_zero _ hn)
  convert h using 1
  change -L^3*r*(1+r)/(1-r)^3 =
    ((L^2*(-L*r))*(1-r)^2-(L^2*r)*(2*(1-r)^(2-1)*(-(-L*r))))/((1-r)^2)^2
  field_simp
  ring

theorem smoothPerronLogThird_hasDerivAt (y : ℝ) {z : ℂ} (hz : 0<z.re) :
    HasDerivAt (smoothPerronLogThird y) (smoothPerronLogFourth y z) z := by
  unfold smoothPerronLogThird smoothPerronLogFourth
  apply HasDerivAt.fun_sum
  intro p hp
  let r := smoothPerronGeo p z
  let L := (Real.log (p:ℝ):ℂ)
  have hn : 1-r ≠ 0 := Complex.slitPlane_ne_zero
    (smoothPerron_factor_slit (mem_saddlePrimes.mp hp).1 hz)
  have hr := smoothPerron_geo_diff p z
  have h1 : HasDerivAt (fun w => 1+smoothPerronGeo p w) (-L*r) z := by
    convert (hasDerivAt_const z (1:ℂ)).add hr using 1
    exact (zero_add _).symm
  have h := ((hr.const_mul (-L^3)).mul h1).div
    ((smoothPerron_denom_diff p z).pow 3) (pow_ne_zero _ hn)
  convert h using 1
  change L^4*r*(1+4*r+r^2)/(1-r)^4 =
    (((-L^3)*(-L*r)*(1+r)+(-L^3)*r*(-L*r))*(1-r)^3 -
      (-L^3)*r*(1+r)*(3*(1-r)^(3-1)*(-(-L*r))))/((1-r)^3)^2
  field_simp
  ring

end
end Patience.Sharp
