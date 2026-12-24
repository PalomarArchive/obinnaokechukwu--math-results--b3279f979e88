module
public import Patience.ButsonMajorHarperNormalMangoldt
public import Patience.ButsonMajorPerronContour
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Abel step in Harper Lemma 1, Appendix A.1, second case

The actual unweighted oscillatory von Mangoldt prefixes are
transferred to the actual weighted prefix. Below y^(1/100)
Chebyshev's unconditional bound suffices. Above it this lemma
uses precisely the post-zero-density bound from Appendix A.1. -/

@[expose] public section
namespace Patience.Sharp
open Finset Set MeasureTheory Real
open ArithmeticFunction hiding log
open scoped Interval Chebyshev
noncomputable section

private def harperAbelCoeff {m : ℕ} (χ : DirichletCharacter ℂ m) (t : ℝ)
    (n : ℕ) : ℂ := (vonMangoldt n:ℂ)*χ (n:ZMod m)*smoothPerronGeo n ((t:ℂ)*Complex.I)

private theorem harperAbelPrefix {m : ℕ} (χ : DirichletCharacter ℂ m) (t x : ℝ) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, harperAbelCoeff χ t n) =
      smoothCharacterMangoldtMoment x χ ((t:ℂ)*Complex.I) := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _),Finset.sum_cons]
  simp [harperAbelCoeff,smoothCharacterMangoldtMoment]

/-- The actual unweighted oscillatory prefix has the unconditional
Chebyshev majorant (before the cutoff y^(1/100)). -/
theorem smoothCharacterMangoldtMoment_vertical_le {m : ℕ}
    (χ : DirichletCharacter ℂ m) (t : ℝ) {x : ℝ} (hx : 0≤x) :
    ‖smoothCharacterMangoldtMoment x χ ((t:ℂ)*Complex.I)‖≤(log 4+4)*x := by
  unfold smoothCharacterMangoldtMoment
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun n => vonMangoldt n) ?_).trans ?_)
  · intro n _
    have hre : ((t:ℂ)*Complex.I).re=0 := by
      simp [Complex.mul_re]
    have hgeo : ‖smoothPerronGeo n ((t:ℂ)*Complex.I)‖=1 := by
      simp only [smoothPerronGeo,Complex.norm_exp,Complex.mul_re,Complex.neg_re,hre,
        Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,mul_zero,sub_zero,exp_zero]
    rw [norm_mul,hgeo,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (vonMangoldt_nonneg (n:=n))]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)
  · exact Chebyshev.psi_le_const_mul_self hx

/-- Literal Abel identity with the positive real cutoff and its natural floor. -/
theorem smoothCharacterMangoldtMoment_abel {m : ℕ}
    (χ : DirichletCharacter ℂ m) (σ t : ℝ) {x : ℝ} (hx : 1≤x) :
    smoothCharacterMangoldtMoment x χ (smoothPerronLine σ t) =
      ((x^(-σ):ℝ):ℂ)*smoothCharacterMangoldtMoment x χ ((t:ℂ)*Complex.I) +
        ∫ u in 1..x, ((σ*u^(-σ-1):ℝ):ℂ)*
          smoothCharacterMangoldtMoment u χ ((t:ℂ)*Complex.I) := by
  let f (u : ℝ) : ℂ := ((u^(-σ):ℝ):ℂ)
  let g (u : ℝ) : ℂ := ((-σ*u^(-σ-1):ℝ):ℂ)
  let P (u : ℝ) := ∑ n ∈ Finset.Icc 0 ⌊u⌋₊, harperAbelCoeff χ t n
  have hd (u : ℝ) (hu : u∈Icc 1 x) : HasDerivAt f (g u) u :=
    (hasDerivAt_rpow_const (Or.inl (by have := hu.1; linarith))).ofReal_comp
  have hg : ContinuousOn g (Icc 1 x) := by
    unfold g
    apply Complex.continuous_ofReal.comp_continuousOn
    apply continuousOn_const.mul
    exact continuousOn_id.rpow_const (fun u hu => Or.inl
      (zero_lt_one.trans_le (show 1≤u from hu.1)).ne')
  have hD : Set.EqOn (deriv f) g (Icc 1 x) := fun u hu => (hd u hu).deriv
  have hD' : Set.EqOn (deriv f) g (Ioc 1 x) := fun u hu => hD (Ioc_subset_Icc_self hu)
  have hi : IntegrableOn (deriv f) (Icc 1 x) :=
    hg.integrableOn_Icc.congr ((ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all _ fun u hu => (hD hu).symm))
  have hab := sum_mul_eq_sub_sub_integral_mul (f:=f) (harperAbelCoeff χ t) zero_le_one hx
    (fun u hu => (hd u hu).differentiableAt) hi
  have hF : ∀ n : ℕ, f n*harperAbelCoeff χ t n =
      (vonMangoldt n:ℂ)*χ (n:ZMod m)*smoothPerronGeo n (smoothPerronLine σ t) := by
    intro n
    by_cases hn : 0<n
    · unfold f smoothPerronLine harperAbelCoeff smoothPerronGeo
      rw [rpow_def_of_pos (show (0:ℝ)<n by exact_mod_cast hn),Complex.ofReal_exp,
        Complex.ofReal_mul,Complex.ofReal_neg,show
          -((σ:ℂ)+(t:ℂ)*Complex.I)*(log (n:ℝ):ℂ)=
            -(σ:ℂ)*(log (n:ℝ):ℂ)+(-((t:ℂ)*Complex.I))*(log (n:ℝ):ℂ) by ring,
        Complex.exp_add]
      ring
    · have : n=0 := by omega
      simp [this,harperAbelCoeff]
  have hzero : P 1=0 := by
    unfold P
    norm_num [show Finset.Icc (0:ℕ) 1={0,1} by decide,harperAbelCoeff,vonMangoldt_apply_one]
  have hsplit : Finset.Ioc (0:ℕ) ⌊x⌋₊ = {1} ∪ Finset.Ioc 1 ⌊x⌋₊ := by
    ext n
    have hN := Nat.one_le_floor_iff x |>.mpr hx
    simp only [Finset.mem_Ioc,Finset.mem_union,Finset.mem_singleton]
    omega
  have hleft : (∑ n ∈ Finset.Ioc ⌊(1:ℝ)⌋₊ ⌊x⌋₊, f n*harperAbelCoeff χ t n) =
      smoothCharacterMangoldtMoment x χ (smoothPerronLine σ t) := by
    unfold smoothCharacterMangoldtMoment
    rw [Nat.floor_one,hsplit,sum_union (by simp)]
    simp only [hF,sum_singleton,vonMangoldt_apply_one,Complex.ofReal_zero,zero_mul,zero_add]
  rw [hleft] at hab
  change _ = f x * P x - f 1 * P 1 - ∫ u in Ioc 1 x, deriv f u * P u at hab
  rw [hzero,mul_zero,sub_zero] at hab
  have hI : (∫ u in Ioc 1 x, deriv f u * P u) =
      ∫ u in Ioc 1 x, g u * P u := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    change deriv f u*P u=g u*P u
    rw [hD' hu]
  rw [hI,← intervalIntegral.integral_of_le hx] at hab
  have hg' (u : ℝ) : g u*P u= -(((σ*u^(-σ-1):ℝ):ℂ)*P u) := by
    unfold g
    push_cast
    ring
  simp_rw [hg',intervalIntegral.integral_neg,sub_neg_eq_add] at hab
  simpa only [P,f,harperAbelPrefix] using hab

private theorem harper_integral_power_le {a b r : ℝ}
    (ha : 0<a) (_hab : a≤b) (hr : -1<r) :
    (∫ u in a..b, u^r) ≤ b^(r+1)/(r+1) := by
  rw [integral_rpow (Or.inl hr)]
  exact div_le_div_of_nonneg_right (sub_le_self _ (rpow_nonneg ha.le _)) (by linarith)

private theorem harper_power_integrable {a b r : ℝ} (ha : 0<a) (hab : a≤b) :
    IntervalIntegrable (fun u : ℝ => u^r) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact continuousOn_id.rpow_const fun u hu =>
    Or.inl (ha.trans_le (show a≤u from hu.1)).ne'

/-- Harper Appendix A.1, second regime: the post-zero-density prefix
estimate on [y^(1/100),y] gives the weighted estimate. Below that
cutoff Chebyshev is unconditional; the integral form of Abel summation
is equivalent to the paper's dyadic use of Abel summation. -/
theorem smoothCharacterMangoldtMoment_weighted_of_prefix {m : ℕ}
    (χ : DirichletCharacter ℂ m) (t : ℝ) {y σ β B Q : ℝ}
    (hy : 2≤y) (hσ : 0≤σ) (hσ₁ : σ<1) (_hβ : 0≤β)
    (hβ₁ : β≤(10/11)*(1-σ)) (hB : 0≤B) (hQ : 0≤Q)
    (hPrefix : ∀ u∈Icc (y^((1/100):ℝ)) y,
      ‖smoothCharacterMangoldtMoment u χ ((t:ℂ)*Complex.I)‖≤ B*(u^(1-β)+Q*u)) :
    ‖smoothCharacterMangoldtMoment y χ (smoothPerronLine σ t)‖≤
      (log 4+4+11*B)*y^(1-σ-β)/(1-σ)+B*Q*y^(1-σ)/(1-σ) := by
  let a := y^((1/100):ℝ)
  let C := log 4+4
  let P (u : ℝ) := smoothCharacterMangoldtMoment u χ ((t:ℂ)*Complex.I)
  let G (u : ℝ) : ℂ := ((σ*u^(-σ-1):ℝ):ℂ)*P u
  have hy₀ : 0<y := by linarith
  have hy₁ : 1≤y := by linarith
  have hC : 0≤C := by unfold C; positivity
  have ha₁ : 1≤a := one_le_rpow hy₁ (by norm_num)
  have ha : 0<a := zero_lt_one.trans_le ha₁
  have hay : a≤y := rpow_le_self_of_one_le hy₁ (by norm_num)
  have hd : 0<1-σ := sub_pos.mpr hσ₁
  have hdβ : 0<1-σ-β := by linarith
  have hI : IntegrableOn G (Icc 1 y) := by
    have hG : IntegrableOn (fun u : ℝ => ((σ*u^(-σ-1):ℝ):ℂ)) (Icc 1 y) := by
      apply ContinuousOn.integrableOn_Icc
      apply Complex.continuous_ofReal.comp_continuousOn
      apply continuousOn_const.mul
      exact continuousOn_id.rpow_const (fun u hu =>
        Or.inl (zero_lt_one.trans_le (show 1≤u from hu.1)).ne')
    simpa only [G,P,harperAbelPrefix] using
      integrableOn_mul_sum_Icc (m:=0) (harperAbelCoeff χ t) zero_le_one hG
  have hIA : IntervalIntegrable G volume 1 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha₁).mpr
      (hI.mono_set (Icc_subset_Icc_right hay))
  have hIY : IntervalIntegrable G volume a y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hay).mpr
      (hI.mono_set (Icc_subset_Icc_left ha₁))
  have hGnorm {u : ℝ} (hu : 0<u) :
      ‖G u‖=σ*u^(-σ-1)*‖P u‖ := by
    rw [show G u=((σ*u^(-σ-1):ℝ):ℂ)*P u from rfl,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hσ (rpow_nonneg hu.le _))]
  have hA : ‖∫ u in 1..a, G u‖ ≤ σ*C*a^(1-σ)/(1-σ) := by
    have hInt := (harper_power_integrable (r:=-σ) zero_lt_one ha₁).const_mul (σ*C)
    calc
      _ ≤ ∫ u in 1..a, ‖G u‖ := intervalIntegral.norm_integral_le_integral_norm ha₁
      _ ≤ ∫ u in 1..a, (σ*C)*u^(-σ) := by
        apply intervalIntegral.integral_mono_on ha₁ hIA.norm hInt
        intro u hu
        have hu₀ : 0<u := zero_lt_one.trans_le hu.1
        rw [hGnorm hu₀]
        have h := mul_le_mul_of_nonneg_left
          (smoothCharacterMangoldtMoment_vertical_le χ t hu₀.le)
          (show 0≤σ*u^(-σ-1) by positivity)
        change _ ≤ σ*u^(-σ-1)*(C*u) at h
        refine h.trans_eq ?_
        rw [show u^(-σ-1)=u^(-σ)/u by rw [rpow_sub hu₀,rpow_one] ]
        field_simp
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul,mul_div_assoc]
        have h := harper_integral_power_le (r:=-σ) zero_lt_one ha₁ (by linarith)
        rw [add_comm (-σ),← sub_eq_add_neg] at h
        exact mul_le_mul_of_nonneg_left h (by positivity)
  have hY : ‖∫ u in a..y, G u‖ ≤
      (σ*B)*y^(1-σ-β)/(1-σ-β)+(σ*B*Q)*y^(1-σ)/(1-σ) := by
    have hInt₁ := (harper_power_integrable (r:=-σ-β) ha hay).const_mul (σ*B)
    have hInt₂ := (harper_power_integrable (r:=-σ) ha hay).const_mul (σ*B*Q)
    calc
      _ ≤ ∫ u in a..y, ‖G u‖ := intervalIntegral.norm_integral_le_integral_norm hay
      _ ≤ ∫ u in a..y, (σ*B)*u^(-σ-β)+(σ*B*Q)*u^(-σ) := by
        apply intervalIntegral.integral_mono_on hay hIY.norm (hInt₁.add hInt₂)
        intro u hu
        have hu₀ : 0<u := ha.trans_le hu.1
        rw [hGnorm hu₀]
        have h := mul_le_mul_of_nonneg_left (hPrefix u hu)
          (show 0≤σ*u^(-σ-1) by positivity)
        refine h.trans_eq ?_
        rw [show u^(-σ-1)=u^(-σ)/u by rw [rpow_sub hu₀,rpow_one],
          show u^(1-β)=u*u^(-β) by rw [show 1-β=1+(-β) by ring,rpow_add hu₀,rpow_one],
          show u^(-σ-β)=u^(-σ)*u^(-β) by rw [sub_eq_add_neg,rpow_add hu₀] ]
        field_simp
      _ ≤ _ := by
        rw [intervalIntegral.integral_add hInt₁ hInt₂,intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,mul_div_assoc,mul_div_assoc]
        have h₁ := harper_integral_power_le (r:=-σ-β) ha hay (by linarith)
        have h₂ := harper_integral_power_le (r:=-σ) ha hay (by linarith)
        rw [show -σ-β+1=1-σ-β by ring] at h₁
        rw [show -σ+1=1-σ by ring] at h₂
        exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
          (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hEnd : ‖((y^(-σ):ℝ):ℂ)*P y‖≤B*y^(1-σ-β)+B*Q*y^(1-σ) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hy₀.le _)]
    refine (mul_le_mul_of_nonneg_left (hPrefix y ⟨hay,le_rfl⟩)
      (rpow_nonneg hy₀.le _)).trans_eq ?_
    have hA : y^(-σ)*y^(1-β)=y^(1-σ-β) := by rw [← rpow_add hy₀]; congr 1; ring
    have hY : y^(-σ)*y=y^(1-σ) := by
      nth_rewrite 2 [← rpow_one y]
      rw [← rpow_add hy₀]
      congr 1
      ring
    rw [show y^(-σ)*(B*(y^(1-β)+Q*y))=
      B*(y^(-σ)*y^(1-β))+B*Q*(y^(-σ)*y) by ring,hA,hY]
  have hSmall : a^(1-σ)≤y^(1-σ-β) := by
    unfold a
    rw [← rpow_mul hy₀.le]
    exact rpow_le_rpow_of_exponent_le hy₁ (by linarith)
  rw [smoothCharacterMangoldtMoment_abel χ σ t hy₁]
  change ‖((y^(-σ):ℝ):ℂ)*P y + ∫ u in 1..y, G u‖≤_
  rw [← intervalIntegral.integral_add_adjacent_intervals hIA hIY]
  refine (norm_add_le _ _).trans ((add_le_add hEnd ((norm_add_le _ _).trans
    (add_le_add hA hY))).trans ?_)
  have hCb : σ*C*a^(1-σ)/(1-σ)≤C*y^(1-σ-β)/(1-σ) := by
    apply div_le_div_of_nonneg_right _ hd.le
    exact mul_le_mul ((mul_le_of_le_one_left hC hσ₁.le)) hSmall (rpow_nonneg ha.le _) hC
  have hBβ : σ*B*y^(1-σ-β)/(1-σ-β)≤11*σ*B*y^(1-σ-β)/(1-σ) := by
    rw [show 11*σ*B*y^(1-σ-β)=σ*B*y^(1-σ-β)*11 by ring]
    apply (div_le_div_iff₀ hdβ hd).mpr
    have h : 1-σ≤11*(1-σ-β) := by linarith
    have H := mul_le_mul_of_nonneg_left h (show 0≤σ*B*y^(1-σ-β) by positivity)
    exact H.trans_eq (by ring)
  have hBβ' : B*y^(1-σ-β)+11*σ*B*y^(1-σ-β)/(1-σ)≤
      11*B*y^(1-σ-β)/(1-σ) := by
    apply (le_div_iff₀ hd).mpr
    rw [add_mul,div_mul_cancel₀ _ hd.ne']
    have H := mul_le_mul_of_nonneg_right (show 1-σ+11*σ≤11 by linarith)
      (show 0≤B*y^(1-σ-β) by positivity)
    convert H using 1 <;> ring
  have hBq : B*Q*y^(1-σ)+(σ*B*Q)*y^(1-σ)/(1-σ)=
      B*Q*y^(1-σ)/(1-σ) := by field_simp; ring
  calc
    _ ≤ (B*y^(1-σ-β)+11*σ*B*y^(1-σ-β)/(1-σ))+
      C*y^(1-σ-β)/(1-σ)+(B*Q*y^(1-σ)+(σ*B*Q)*y^(1-σ)/(1-σ)) := by linarith
    _ = (B*y^(1-σ-β)+11*σ*B*y^(1-σ-β)/(1-σ))+
        C*y^(1-σ-β)/(1-σ)+B*Q*y^(1-σ)/(1-σ) := by rw [hBq]
    _ ≤ 11*B*y^(1-σ-β)/(1-σ)+C*y^(1-σ-β)/(1-σ)+B*Q*y^(1-σ)/(1-σ) := by linarith only [hBβ']
    _ = _ := by unfold C; ring

end
end Patience.Sharp
