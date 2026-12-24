module
public import Patience.ButsonMajorPerronKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Hildebrand–Tenenbaum central norm damping

The fixed-polylog compact-positive-α specialization of Lemma 8(i),
proof (3.11), (3.13), (3.17), for the actual finite Euler product.
The displayed squared version leaves no square-root convention. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The exact Euler-factor squared modulus identity (HT (3.17)). -/
theorem smoothPerron_factor_norm_sq (p : ℕ) (a τ : ℝ) (hp : p.Prime) :
    ‖1-smoothPerronGeo p ((a:ℂ)+(τ:ℂ)*Complex.I)‖^2 =
      (1-(p:ℝ)^(-a))^2 + 2*(p:ℝ)^(-a)*(1-cos (τ*log (p:ℝ))) := by
  let r := (p:ℝ)^(-a)
  let v := τ*log (p:ℝ)
  have hG : smoothPerronGeo p ((a:ℂ)+(τ:ℂ)*Complex.I) =
      (r:ℂ)*Complex.exp ((-v:ℝ)*Complex.I) := by
    have hEq : -((a:ℂ)+(τ:ℂ)*Complex.I)*(log (p:ℝ):ℂ) =
        -(a:ℂ)*(log (p:ℝ):ℂ)+((-v:ℝ):ℂ)*Complex.I := by
      unfold v
      push_cast
      ring
    rw [smoothPerronGeo,hEq,Complex.exp_add]
    congr 1
    exact smoothPerronGeo_ofReal hp a
  rw [hG,← Complex.normSq_eq_norm_sq]
  have hunit : Real.cos v^2+Real.sin v^2=1 := by linarith only [Real.sin_sq_add_cos_sq v]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
    sub_zero,add_zero,Complex.exp_re,Complex.exp_im,Complex.I_re,Complex.I_im,
    mul_one,Real.exp_zero,Real.cos_neg,Real.sin_neg]
  linear_combination r^2*hunit

private theorem powVariance_ratio {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0<a) :
    (log (p:ℝ))^2*(p:ℝ)^(-a)/(1-(p:ℝ)^(-a))^2 =
      (log (p:ℝ))^2*(p:ℝ)^a/((p:ℝ)^a-1)^2 := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  let r := (p:ℝ)^a
  have hr : 1<r := one_lt_rpow hp1 ha
  have h0 : r≠0 := (zero_lt_one.trans hr).ne'
  have h1 : r-1≠0 := (sub_pos.mpr hr).ne'
  rw [rpow_neg hp0.le]
  change _*r⁻¹/(1-r⁻¹)^2 = _*r/(r-1)^2
  field_simp

private theorem exp_neg_lower_log {X B : ℝ} (hX : 0≤X) (hXB : X≤B) :
    (1+X)⁻¹ ≤ Real.exp (-X/(1+B)) := by
  have hB := hX.trans hXB
  have hd : 0<1+B := by linarith
  have h1 : 0<1+X := by linarith
  rw [← Real.exp_log h1,← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have hh := le_log_one_add_of_nonneg hX
  have hh' : X/(1+B) ≤ 2*X/(X+2) := by
    apply (div_le_div_iff₀ hd (by linarith : 0<X+2)).mpr
    nlinarith [mul_nonneg hX (sub_nonneg.mpr hXB),mul_nonneg hX hB]
  have hlog := hh'.trans hh
  rw [neg_div]
  linarith

private theorem smoothPerron_factor_damped {p : ℕ} (hp : p.Prime)
    {a b τ : ℝ} (hb : 0<b) (hba : b≤a) (hτ : |τ*log (p:ℝ)|≤1) :
    ‖(1-smoothPerronGeo p ((a:ℂ)+(τ:ℂ)*Complex.I))⁻¹‖^2 ≤
      ((1-(p:ℝ)^(-a))⁻¹)^2 *
        Real.exp (-(4/π^2/(1+(1-(2:ℝ)^(-b))⁻¹^2)) *
          τ^2*((log (p:ℝ))^2*(p:ℝ)^a/((p:ℝ)^a-1)^2)) := by
  let r := (p:ℝ)^(-a)
  let v := τ*log (p:ℝ)
  let d := 1 - (2:ℝ)^(-b)
  let X := 2*r*(1-cos v)/(1-r)^2
  let U := d⁻¹^2
  have ha := hb.trans_le hba
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hr0 : 0<r := rpow_pos_of_pos (zero_lt_one.trans hp1) _
  have hr1 : r<1 := rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hd : 0<d := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hdr : d≤1-r := by
    apply sub_le_sub_left
    exact (rpow_le_rpow_of_exponent_le hp1.le (by linarith : -a≤ -b)).trans
      (rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith))
  have hdn : 0<(1-r)^2 := sq_pos_of_pos (by linarith)
  have hX : 0≤X := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one v))) hdn.le
  have hnum : 2*r*(1-cos v) ≤ 1 := by
    have hlo := one_sub_sq_div_two_le_cos (x:=v)
    have hvsq : v^2≤1 := by
      obtain ⟨hvn,hvp⟩ := abs_le.mp hτ
      nlinarith [mul_nonneg (show 0≤1-v by linarith) (show 0≤1+v by linarith)]
    nlinarith [mul_nonneg hr0.le (show 0≤v^2/2-(1-cos v) by linarith),
      mul_nonneg hr0.le (sub_nonneg.mpr hvsq)]
  have hXB : X≤U := by
    dsimp [X,U]
    calc
      _ ≤ 1/(1-r)^2 := div_le_div_of_nonneg_right hnum hdn.le
      _ ≤ 1/d^2 := one_div_le_one_div_of_le (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le hdr 2)
      _ = _ := by rw [one_div,inv_pow]
  have hπ : |v|≤π := hτ.trans (by linarith [Real.pi_gt_three])
  have hcos := Real.cos_le_one_sub_mul_cos_sq hπ
  have hlow : (4/π^2)*v^2*r/(1-r)^2 ≤ X := by
    change (4/π^2)*v^2*r/(1-r)^2 ≤ 2*r*(1-cos v)/(1-r)^2
    apply div_le_div_of_nonneg_right _ hdn.le
    calc
      _ = (2*r)*((2/π^2)*v^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (show (2/π^2)*v^2 ≤ 1-cos v by linarith) (by positivity)
  have hNorm := smoothPerron_factor_norm_sq p a τ hp
  rw [norm_inv,inv_pow,hNorm]
  have heq : (1-r)^2+2*r*(1-cos v)=(1-r)^2*(1+X) := by
    unfold X
    field_simp
  change (((1-r)^2+2*r*(1-cos v))⁻¹) ≤ _
  rw [heq,mul_inv_rev,mul_comm]
  have hcoef : (4/π^2)*v^2*r/(1-r)^2/(1+U) =
      (4/π^2/(1+U))*τ^2*((log (p:ℝ))^2*(p:ℝ)^a/((p:ℝ)^a-1)^2) := by
    rw [← powVariance_ratio hp ha]
    unfold v r
    ring
  have hinv := exp_neg_lower_log hX hXB
  have h_exp : Real.exp (-X/(1+U)) ≤
      Real.exp (-(4/π^2/(1+U))*τ^2*((log (p:ℝ))^2*(p:ℝ)^a/((p:ℝ)^a-1)^2)) := by
    apply Real.exp_le_exp.mpr
    have hh := div_le_div_of_nonneg_right hlow (show 0≤1+U by positivity)
    rw [hcoef] at hh
    rw [neg_div,neg_mul,neg_mul]
    exact neg_le_neg hh
  rw [inv_pow]
  exact mul_le_mul_of_nonneg_left (hinv.trans h_exp) (by positivity)

/-- Central Gaussian decay on the actual finite ζ-product, uniform
for a fixed positive lower endpoint b of the saddle. -/
theorem smoothPerronEuler_central_damping {a b y τ : ℝ}
    (hb : 0<b) (hba : b≤a) (_hy : 2≤y) (hτ : |τ| *log y ≤ 1) :
    ‖smoothPerronEuler y ((a:ℂ)+(τ:ℂ)*Complex.I)‖ ≤
      friableRealZeta y a *
        Real.exp (-(2/π^2/(1+(1-(2:ℝ)^(-b))⁻¹^2))*τ^2*smoothPerronRealVariance y a) := by
  let P := saddlePrimes y
  let c := 2/π^2/(1+(1-(2:ℝ)^(-b))⁻¹^2)
  let V (p : ℕ) := (log (p:ℝ))^2*(p:ℝ)^a/((p:ℝ)^a-1)^2
  let F (p : ℕ) := (1-smoothPerronGeo p ((a:ℂ)+(τ:ℂ)*Complex.I))⁻¹
  let W (p : ℕ) := ((1-(p:ℝ)^(-a))⁻¹)^2
  let G (p : ℕ) := Real.exp (-(2*c)*τ^2*V p)
  have hterm (p : ℕ) (hp : p∈P) : ‖F p‖^2 ≤ W p * G p := by
    obtain ⟨hpr,hpy⟩ := mem_saddlePrimes.mp hp
    have hp1 : (1:ℝ)<p := by exact_mod_cast hpr.one_lt
    have hp0 : (0:ℝ)<p := zero_lt_one.trans hp1
    have hl := log_le_log hp0 hpy
    have hτp : |τ*log (p:ℝ)|≤1 := by
      rw [abs_mul,abs_of_nonneg (log_nonneg hp1.le)]
      exact (mul_le_mul_of_nonneg_left hl (abs_nonneg τ)).trans hτ
    have he : 2*c = 4/π^2/(1+(1-(2:ℝ)^(-b))⁻¹^2) := by
      unfold c
      ring
    simpa only [F,W,G,V,he] using smoothPerron_factor_damped hpr hb hba hτp
  have hsq : ‖smoothPerronEuler y ((a:ℂ)+(τ:ℂ)*Complex.I)‖^2 ≤
      (friableRealZeta y a * Real.exp (-c*τ^2*smoothPerronRealVariance y a))^2 := by
    calc
      _ = ∏ p ∈ P, ‖F p‖^2 := by
        change ‖∏ p ∈ P, F p‖^2 = _
        rw [norm_prod, Finset.prod_pow]
      _ ≤ ∏ p ∈ P, W p * G p := Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) hterm
      _ = _ := by
        unfold smoothPerronRealVariance friableRealZeta W G V
        rw [Finset.prod_mul_distrib,Finset.prod_pow,← Real.exp_sum,
          ← Finset.mul_sum,mul_pow,← Real.exp_natCast_mul]
        ring_nf
        rfl
  exact (sq_le_sq₀ (norm_nonneg _) (by
    exact mul_nonneg (friableRealZeta_pos y (hb.trans_le hba)).le (exp_pos _).le)).mp hsq


end
end Patience.Sharp
