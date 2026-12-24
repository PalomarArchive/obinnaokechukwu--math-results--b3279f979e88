module
public import Patience.ButsonMajorHarperDensitySum
public import Patience.ButsonMajorHarperRightSizing
public import Patience.ButsonMajorHarperNormalRectangle

/-! # The positive-contour form of Harper's primitive Mangoldt prefix -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset Set
noncomputable section

/-- A finite-subset form of log-free zero density, with the actual
source exponent `E(1−σ)`. The sum counts analytic multiplicities. -/
def smoothHarperPrimitiveLogFreeDensity (D E : ℝ) : Prop :=
  ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
    χ.IsPrimitive → χ≠1 → ∀ Y σ : ℝ, 1≤Y → σ∈Set.Icc (1/2:ℝ) 1 →
    ∀ S : Finset ℂ, (∀ ρ∈S, σ≤ρ.re ∧ |ρ.im|≤Y ∧ χ.LFunction ρ=0) →
      ∑ ρ∈S, (analyticOrderNatAt χ.LFunction ρ:ℝ)≤D*((m:ℝ)*Y)^(E*(1-σ))

/-- The actual weighted-at-imaginary-frequency primitive prefix, using
the true log-free density bound and the true zero-free rectangle.
The three explicit positive errors can be absorbed at polylog scale. -/
theorem smoothHarperPrimitive_prefix_of_density {D a₀ E : ℝ} (hD : 0<D) (ha₀ : 0<a₀) (hE : 0<E)
    (hDensity : smoothHarperPrimitiveLogFreeDensity D E) :
    ∃ A c : ℝ, 0<A ∧ 0<c ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      χ.IsPrimitive → χ≠1 → ∀ τ Y x ε : ℝ, 4≤Y → Real.exp 1≤x →
      |τ|≤Y/2 → 0<ε → a₀≤ε*Real.log x → ((m:ℝ)*Y)^(E/3)≤x^((1/60):ℝ) →
      smoothHarperZeroFree χ ε Y →
        ‖smoothCharacterMangoldtMoment x χ ((τ:ℂ)*I)‖≤ A*(
          x^(1-(9/10:ℝ)*ε) + Real.log (2*x) +
          (x/Y)*(Real.log (2*x))^2 +
          (x^((11/12):ℝ)*Y^2+x/Y)*
            (Real.log (16*((m:ℝ)+1)*(|τ|+Y+7)/c))^2) := by
  obtain ⟨A,c,hA,hc,hForm⟩ := smoothHarperPositive_quantitative_formula
  let c' := min c c⁻¹
  have hc' : 0<c' := lt_min hc (inv_pos.mpr hc)
  let ex := Real.exp 1
  let M := 64+4*ex*(Real.log 4+4)/Real.log 2
  let R := (6/5:ℝ)*D/(1-Real.exp (-(9/10:ℝ)*a₀))
  let B := R+16+4*M+A*(1+4*ex)
  have hL₂ : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hL₄ : 0<Real.log (4:ℝ) := Real.log_pos (by norm_num)
  have hR₀ : 0<1-Real.exp (-(9/10:ℝ)*a₀) := by
    have := Real.exp_lt_one_iff.mpr (show -(9/10:ℝ)*a₀<0 by linarith)
    linarith
  have hEx : 0<ex := Real.exp_pos _
  have hM : 0<M := by unfold M; positivity
  have hR : 0<R := by unfold R; positivity
  have hB : 0<B := by unfold B; positivity
  refine ⟨B,c',hB,hc',?_⟩
  intro m _ χ hp hχ τ Y x ε hY hx hτ hε ha₀x hxQ hZF
  let T := Y/4
  let a := 1+(Real.log x)⁻¹
  let Q := (m:ℝ)*Y
  let L := Real.log (16*((m:ℝ)+1)*(|τ|+Y+7)/c')
  have hX : 1<x := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hx
  have hX₀ := zero_lt_one.trans hX
  have hY₀ : 0<Y := by linarith
  have hT : 1≤T := by unfold T; linarith
  have hm : (1:ℝ)≤m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hQ : 1≤Q := one_le_mul_of_one_le_of_one_le hm (by linarith)
  obtain ⟨ha,ha',hxA,hRight⟩ := smoothHarper_right_envelope_logarithmic hx (show 0<T by linarith)
  obtain ⟨H,l,hH,hl,S,hS,hF⟩ := hForm m χ hp hχ τ T x a hT hX.le ha ha'
  let μ (w : ℂ) : ℝ := analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*I)
  have hSZ (w : ℂ) (hw : w∈S) :
      l≤w.re ∧ |(w+(τ:ℂ)*I).im|≤Y ∧ χ.LFunction (w+(τ:ℂ)*I)=0 := by
    obtain ⟨hr,hi,hz⟩ := (hS w).mp hw
    refine ⟨hr.1,?_,hz⟩
    have hIm := (abs_add_le w.im τ).trans (add_le_add (abs_le.mpr hi) hτ)
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero]
    exact hIm.trans (by have := hH.2; change H<Y/4+1 at this; linarith)
  have hβ (w : ℂ) (hw : w∈S) : 5/6≤w.re ∧ w.re≤1-ε := by
    obtain ⟨hr,hi,hz⟩ := hSZ w hw
    refine ⟨hl.1.le.trans hr,?_⟩
    apply le_of_not_gt
    intro hh
    exact hZF _ (by simpa [Complex.add_re,Complex.mul_re] using hh) hi hz
  have hDens (σ : ℝ) (hσ : σ∈Set.Icc (1/2:ℝ) 1) :
      ∑ w∈S.filter (fun w => σ≤w.re), μ w≤D*Q^(E*(1-σ)) := by
    let f (w : ℂ) := w+(τ:ℂ)*I
    let Z := (S.filter (fun w => σ≤w.re)).image f
    have h := hDensity m χ hp hχ Y σ (by linarith) hσ Z (fun ρ hρ => by
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hρ
      obtain ⟨hwS,hr⟩ := mem_filter.mp hw
      exact ⟨by simpa [f,Complex.add_re,Complex.mul_re] using hr,(hSZ w hwS).2⟩)
    unfold Z at h
    rw [sum_image (fun u _ v _ huv => add_right_cancel huv)] at h
    exact h
  have hResid := smoothHarperPositive_zero_sum_of_density χ hX hQ hE hxQ hε ha₀ ha₀x hD.le S hβ hDens
  let Z := ∑ w ∈ S, (-((analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*I):ℕ):ℂ)*
      Complex.exp (w*(Real.log x:ℂ))/w)
  have hE₁ : 0≤Real.log (2*x) := Real.log_nonneg (by linarith)
  have hT' : T≤Y := by unfold T; linarith
  let V (u : ℝ) := 16*((m:ℝ)+1)*(|τ|+u+7)
  have hV : 1≤V T := by
    unfold V
    have hM' : (1:ℝ)≤(m:ℝ)+1 := by linarith
    have hU : 1≤|τ|+T+7 := by linarith [abs_nonneg τ]
    calc
      (1:ℝ) = 16*1*1/16 := by norm_num
      _ ≤ 16*1*1 := by norm_num
      _ ≤ _ := by gcongr
  have hVV : V T≤V Y := by unfold V; gcongr
  have hV₀ := zero_lt_one.trans_le hV
  have hVY := hV₀.trans_le hVV
  have hL' : (Real.log (V T/c))^2≤L^2 := by
    have hU : Real.log (V T/c)≤L := by
      change _≤Real.log (V Y/c')
      exact Real.log_le_log (div_pos hV₀ hc) (div_le_div₀ hVY.le hVV hc' (min_le_left _ _))
    have hLo : -Real.log (V T/c)≤L := by
      change _≤Real.log (V Y/c')
      rw [← Real.log_inv, inv_div]
      apply Real.log_le_log (div_pos hc hV₀)
      apply (div_le_div_of_nonneg_left hc.le zero_lt_one hV).trans
      rw [div_one]
      calc
        c = 1/c⁻¹ := by simp
        _ ≤ V Y/c' := div_le_div₀ hVY.le (hV.trans hVV) hc' (min_le_right _ _)
    have hAbs : |Real.log (V T/c)|≤L := abs_le.mpr ⟨by linarith,hU⟩
    have hL : 0≤L := (abs_nonneg _).trans hAbs
    have h := (sq_le_sq₀ (abs_nonneg (Real.log (V T/c))) hL).mpr hAbs
    simpa only [sq_abs] using h
  have ht : x/T=4*(x/Y) := by unfold T; ring
  have haDiv : x^a/T=4*ex*(x/Y) := by rw [hxA]; unfold T ex; ring
  have hAcoef : x^((11/12):ℝ)*T^2+x^a/T≤(1+4*ex)*(x^((11/12):ℝ)*Y^2+x/Y) := by
    have hSq := pow_le_pow_left₀ (show 0≤T by linarith) hT' 2
    have hP := mul_le_mul_of_nonneg_left hSq (show 0≤x^((11/12):ℝ) by positivity)
    rw [haDiv]
    have hU : 0≤4*ex*(x^((11/12):ℝ)*Y^2) := by positivity
    have hW : 0≤x/Y := by positivity
    nlinarith only [hP,hU,hW]
  have hErr : A*(x^((11/12):ℝ)*T^2+x^a/T)*(Real.log (V T/c))^2 ≤
      (A*(1+4*ex))*((x^((11/12):ℝ)*Y^2+x/Y)*L^2) := by
    have hZ := mul_le_mul hAcoef hL' (sq_nonneg _)
      (show 0≤(1+4*ex)*(x^((11/12):ℝ)*Y^2+x/Y) by positivity)
    have hh := mul_le_mul_of_nonneg_left hZ hA.le
    nlinarith only [hh]
  have hTrunc : 2*x^a*(T*Real.log 2)⁻¹*(a*(Real.log 4+4)/(a-1))+
      (8*Real.log (2*x))*(2+2*(2*x/T)*(1+Real.log (2*x))) ≤
      16*Real.log (2*x)+(4*M)*((x/Y)*(Real.log (2*x))^2) := by
    apply hRight.trans_eq
    rw [ht]
    unfold M ex
    ring
  have hRes : ‖Z‖≤R*x^(1-(9/10:ℝ)*ε) := hResid.trans_eq (by unfold R; ring)
  calc
    _ = ‖(smoothCharacterMangoldtMoment x χ ((τ:ℂ)*I)-Z)+Z‖ := by rw [sub_add_cancel]
    _ ≤ ‖smoothCharacterMangoldtMoment x χ ((τ:ℂ)*I)-Z‖+‖Z‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hF hRes
    _ ≤ 16*Real.log (2*x)+(4*M)*((x/Y)*(Real.log (2*x))^2)+
       (A*(1+4*ex))*((x^((11/12):ℝ)*Y^2+x/Y)*L^2)+R*x^(1-(9/10:ℝ)*ε) :=
      add_le_add (add_le_add hTrunc hErr) le_rfl
    _ ≤ _ := by
      have h₁ : 16≤B := by unfold B; linarith [show 0≤A*(1+4*ex) by positivity]
      have h₂ : 4*M≤B := by unfold B; linarith [show 0≤A*(1+4*ex) by positivity]
      have h₃ : A*(1+4*ex)≤B := by unfold B; linarith
      have h₄ : R≤B := by unfold B; linarith [show 0≤A*(1+4*ex) by positivity]
      have h₁' := mul_le_mul_of_nonneg_right h₁ hE₁
      have h₂' := mul_le_mul_of_nonneg_right h₂ (show 0≤(x/Y)*(Real.log (2*x))^2 by positivity)
      have h₃' := mul_le_mul_of_nonneg_right h₃
        (show 0≤(x^((11/12):ℝ)*Y^2+x/Y)*L^2 by positivity)
      have h₄' := mul_le_mul_of_nonneg_right h₄ (show 0≤x^(1-(9/10:ℝ)*ε) by positivity)
      change _≤B*(x^(1-(9/10:ℝ)*ε)+Real.log (2*x)+(x/Y)*(Real.log (2*x))^2+
        (x^((11/12):ℝ)*Y^2+x/Y)*L^2)
      nlinarith only [h₁',h₂',h₃',h₄']

end
end Patience.Sharp
