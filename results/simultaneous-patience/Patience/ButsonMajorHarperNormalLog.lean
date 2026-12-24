module
public import Patience.ButsonMinorPointCharacterEuler
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Harper's finite logarithm on the normal-character contour

Harper, arXiv:1208.5992v1, §3.1. The horizontal drift in the
proof of Proposition 1 uses the sum of the factor logarithms.
The quantitative prime-sum estimate that bounds its derivative
is a separate analytic input. -/

@[expose] public section
namespace Patience.Sharp
open Finset Set
noncomputable section

/-- The literal sum of principal factor logarithms of the finite twisted product. -/
def smoothCharacterLog (y : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m) (s : ℂ) : ℂ :=
  ∑ p ∈ saddlePrimes y, -Complex.log (1-χ (p:ZMod m)*smoothPerronGeo p s)

/-- The complex logarithmic derivative of the finite twisted product. -/
def smoothCharacterLogSlope (y : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m) (s : ℂ) : ℂ :=
  ∑ p ∈ saddlePrimes y, (let r := χ (p:ZMod m)*smoothPerronGeo p s;
    -(Real.log (p:ℝ):ℂ)*r/(1-r))

private theorem characterFactor_slit {m p : ℕ} (χ : DirichletCharacter ℂ m)
    (hp : p.Prime) {s : ℂ} (hs : 0<s.re) :
    1-χ (p:ZMod m)*smoothPerronGeo p s ∈ Complex.slitPlane := by
  have h := smoothPerronGeo_norm_lt_one hp hs
  have hn : ‖χ (p:ZMod m)*smoothPerronGeo p s‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans_lt h
  rw [Complex.mem_slitPlane_iff]
  apply Or.inl
  simp only [Complex.sub_re,Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt hn)

theorem smoothCharacterLog_exp (y : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    {s : ℂ} (hs : 0<s.re) :
    Complex.exp (smoothCharacterLog y χ s) = smoothCharacterEuler y χ s := by
  rw [smoothCharacterLog,Complex.exp_sum,smoothCharacterEuler]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Complex.exp_neg,Complex.exp_log (Complex.slitPlane_ne_zero
    (characterFactor_slit χ (mem_saddlePrimes.mp hp).1 hs))]

theorem smoothCharacterLog_hasDerivAt (y : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    {s : ℂ} (hs : 0<s.re) :
    HasDerivAt (smoothCharacterLog y χ) (smoothCharacterLogSlope y χ s) s := by
  unfold smoothCharacterLog smoothCharacterLogSlope
  apply HasDerivAt.fun_sum
  intro p hp
  let A := (Real.log (p:ℝ):ℂ)
  have h₀ : HasDerivAt (fun w : ℂ => -w*A) (-A) s := by
    simpa using ((hasDerivAt_id s).neg.mul_const A)
  have h₁ : HasDerivAt (smoothPerronGeo p) (-A*smoothPerronGeo p s) s := by
    rw [mul_comm (-A)]
    exact h₀.cexp
  have hd := (hasDerivAt_const s (1:ℂ)).sub (h₁.const_mul (χ (p:ZMod m)))
  have h := ((Complex.hasDerivAt_log
    (characterFactor_slit χ (mem_saddlePrimes.mp hp).1 hs)).comp s hd).neg
  convert h using 1
  · rfl
  · simp only [zero_sub,div_eq_mul_inv,neg_mul]
    ring

/-- Real horizontal comparison of the actual complex logarithm used on
Harper's rectangle. The premise bounds the actual derivative on that edge. -/
theorem smoothCharacterLog_horizontal {m : ℕ} (χ : DirichletCharacter ℂ m)
    (y t : ℝ) {a b C : ℝ} (ha : 0<a) (hab : a≤b)
    (hC : ∀ u∈Ico a b, ‖smoothCharacterLogSlope y χ ((u:ℂ)+(t:ℂ)*Complex.I)‖≤C) :
    ‖smoothCharacterLog y χ ((b:ℂ)+(t:ℂ)*Complex.I) -
      smoothCharacterLog y χ ((a:ℂ)+(t:ℂ)*Complex.I)‖ ≤ C*(b-a) := by
  let f (u : ℝ) := smoothCharacterLog y χ ((u:ℂ)+(t:ℂ)*Complex.I)
  let g (u : ℝ) := smoothCharacterLogSlope y χ ((u:ℂ)+(t:ℂ)*Complex.I)
  have hd (u : ℝ) (hu : u∈Icc a b) : HasDerivAt f (g u) u := by
    have hz : 0<((u:ℂ)+(t:ℂ)*Complex.I).re := by
      simpa using ha.trans_le hu.1
    have h := (smoothCharacterLog_hasDerivAt y χ hz).comp
      (u:ℂ) ((hasDerivAt_id (u:ℂ)).add_const ((t:ℂ)*Complex.I))
    simpa only [Function.comp_def,id_eq,mul_one] using h.comp_ofReal
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u hu => (hd u hu).hasDerivWithinAt) hC b ⟨hab,le_rfl⟩

/-- On any positive vertical line the actual twisted product is bounded by
the actual real untwisted Euler product at that abscissa. -/
theorem smoothCharacterEuler_norm_le_zeta (y : ℝ) {m : ℕ}
    (χ : DirichletCharacter ℂ m) {s : ℂ} (hs : 0<s.re) :
    ‖smoothCharacterEuler y χ s‖ ≤ friableRealZeta y s.re := by
  unfold smoothCharacterEuler friableRealZeta
  rw [norm_prod]
  apply Finset.prod_le_prod₀
  · exact fun _ _ => norm_nonneg _
  intro p hp
  have hpr := (mem_saddlePrimes.mp hp).1
  let r := χ (p:ZMod m)*smoothPerronGeo p s
  have h₀ : ‖r‖≤(p:ℝ)^(-s.re) := by
    rw [show r=χ (p:ZMod m)*smoothPerronGeo p s from rfl,norm_mul,← smoothPerronGeo_norm hpr s]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  have hr := smoothPerronGeo_norm_lt_one hpr hs
  rw [smoothPerronGeo_norm hpr] at hr
  have hden : 1-(p:ℝ)^(-s.re)≤‖1-r‖ := by
    calc
      _ ≤ 1-‖r‖ := sub_le_sub_left h₀ 1
      _ ≤ _ := by simpa only [norm_one] using norm_sub_norm_le (1:ℂ) r
  rw [norm_inv]
  exact inv_anti₀ (sub_pos.mpr hr) hden

/-- The actual numerator on the left of the saddle is suppressed by the
horizontal logarithmic drift in Harper's proof of Proposition 1. -/
theorem smoothCharacterEuler_horizontal_numerator {m : ℕ}
    (χ : DirichletCharacter ℂ m) (y t : ℝ) {x a b : ℝ}
    (hx : 0<x) (ha : 0<a) (hab : a≤b)
    (h : ∀ u∈Ico a b,
      ‖smoothCharacterLogSlope y χ ((u:ℂ)+(t:ℂ)*Complex.I)‖≤Real.log x/2) :
    ‖Complex.exp (((a:ℂ)+(t:ℂ)*Complex.I)*(Real.log x:ℂ))*
      smoothCharacterEuler y χ ((a:ℂ)+(t:ℂ)*Complex.I)‖ ≤
      (x^b*friableRealZeta y b)*Real.exp (-(b-a)*Real.log x/2) := by
  let z (u : ℝ) : ℂ := (u:ℂ)+(t:ℂ)*Complex.I
  have hz (u : ℝ) : (z u).re=u := by simp [z,Complex.add_re,Complex.mul_re]
  have hd₀ := smoothCharacterLog_horizontal χ y t ha hab h
  change ‖smoothCharacterLog y χ (z b)-smoothCharacterLog y χ (z a)‖ ≤ _ at hd₀
  rw [norm_sub_rev] at hd₀
  have hd := (Complex.re_le_norm (smoothCharacterLog y χ (z a) -
    smoothCharacterLog y χ (z b))).trans hd₀
  have hs (u : ℝ) : ‖Complex.exp (z u*(Real.log x:ℂ))‖=x^u := by
    rw [Complex.norm_exp,Real.rpow_def_of_pos hx,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,hz,mul_comm]
  have hb : 0<(z b).re := by rw [hz]; exact ha.trans_le hab
  have hac : 0<(z a).re := by rwa [hz]
  have hn := smoothCharacterEuler_norm_le_zeta y χ hb
  rw [hz] at hn
  change ‖Complex.exp (z a*(Real.log x:ℂ))*smoothCharacterEuler y χ (z a)‖ ≤ _
  rw [norm_mul,hs,← smoothCharacterLog_exp y χ hac,Complex.norm_exp]
  calc
    _ ≤ x^a*Real.exp ((smoothCharacterLog y χ (z b)).re+(Real.log x/2)*(b-a)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      rw [Complex.sub_re] at hd
      linarith
    _ = x^b*(‖smoothCharacterEuler y χ (z b)‖*
        Real.exp (-(b-a)*Real.log x/2)) := by
      rw [← smoothCharacterLog_exp y χ hb,Complex.norm_exp,Real.rpow_def_of_pos hx,
        Real.rpow_def_of_pos hx,← Real.exp_add,← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr

end
end Patience.Sharp
