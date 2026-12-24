module
public import Patience.ButsonMajorHarperSelectedSides
public import Patience.ButsonMajorHarperNearCard
public import Patience.ButsonMajorHarperAllCard

/-! # Quantitative positive shift with the actual ordinary zero sum

Absolute horizontal and left-side errors follow from the checked
local logarithmic derivative and actual short-band counts.
This does not estimate the zero sum or claim log-free density. -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset Set
noncomputable section

theorem smoothHarperPositive_quantitative_formula :
    ∃ A c : ℝ, 0<A ∧ 0<c ∧
    ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ.IsPrimitive → χ≠1 →
    ∀ τ T x a : ℝ, 1≤T → 1≤x → 1<a → a≤2 →
    ∃ H l : ℝ, H∈Set.Ioo T (T+1) ∧ l∈Set.Ioo (5/6) (11/12) ∧
      ∃ S : Finset ℂ,
      (∀ z, z∈S ↔ z.re∈Set.Icc l a ∧ z.im∈Set.Icc (-H) H ∧
        χ.LFunction (z+(τ:ℂ)*I)=0) ∧
      ‖smoothCharacterMangoldtMoment x χ ((τ:ℂ)*I)-
        ∑ w ∈ S, (-((analyticOrderNatAt χ.LFunction (w+(τ:ℂ)*I):ℕ):ℂ)*
          exp (w*(Real.log x:ℂ))/w)‖≤
        (2*x^a*(T*Real.log 2)⁻¹*(a*(Real.log 4+4)/(a-1))+
          (8*Real.log (2*x))*(2+2*(2*x/T)*(1+Real.log (2*x))))+
        A*(x^((11/12):ℝ)*T^2+x^a/T)*
          (Real.log (16*((m:ℝ)+1)*(|τ|+T+7)/c))^2 := by
  obtain ⟨C,D,c₁,hC,hD,hc₁,hSides⟩ := smoothHarperPositive_selected_sides
  obtain ⟨c₂,hc₂,hNear⟩ := smoothHarperShifted_near_height_card
  obtain ⟨c₃,hc₃,hAll⟩ := smoothHarperShifted_full_height_card
  let c := min 1 (min c₁ (min c₂ c₃))
  have hc : 0<c := lt_min one_pos (lt_min hc₁ (lt_min hc₂ hc₃))
  have hc₀ : c≤1 := min_le_left _ _
  have hc₁' : c≤c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hc₂' : c≤c₂ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hc₃' : c≤c₃ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let q := (Real.log ((31/16)/(15/8)))⁻¹
  have hq : 0<q := inv_pos.mpr (Real.log_pos (by norm_num))
  let B := C+D*(36*(18*q+2)+3*(8*q+2))
  have hB : 0<B := by unfold B; positivity
  let A := 8*B/(2*Real.pi)
  have hA : 0<A := by unfold A; positivity
  refine ⟨A,c,hA,hc,?_⟩
  intro m _ χ hp hχ τ T x a hT hx ha ha'
  obtain ⟨S,hS,H,l,hH,hl,hBdry,hHoriz,hVert⟩ := hSides m χ hχ τ T hT a ha ha'
  let Snear := S.filter (fun w => abs w.im ∈ Set.Icc (T-1) (T+2))
  let L := Real.log (16*((m:ℝ)+1)*(|τ|+T+7)/c)
  let F := C*Real.log ((m:ℝ)*(|τ|+T+5))
  let G := D*Real.log (16*((m:ℝ)+1)*(|τ|+T+5)/c₁)
  let Bh := F+G/(1/(3*((Snear.card:ℝ)+2)))
  let Bl := F+G/((1/12)/(3*((S.card:ℝ)+2)))
  have hm : (1:ℝ)≤m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hT₀ : 0<T := by linarith
  have hH₀ : 0<H := hT₀.trans hH.1
  have hl₀ : 0<l := by linarith [hl.1]
  have hla : l<a := by linarith [hl.2]
  have hLarge : 16*((m:ℝ)+1)*(|τ|+T+7)≥4 := by
    nlinarith only [hm,hT,abs_nonneg τ,mul_nonneg
      (show 0≤(m:ℝ)+1 by linarith) (abs_nonneg τ),
      mul_nonneg (show 0≤(m:ℝ)-1 by linarith) (show 0≤T-1 by linarith)]
  have hL : 1≤L := by
    unfold L
    rw [← Real.log_exp (1:ℝ)]
    apply Real.log_le_log (Real.exp_pos _)
    apply (le_div_iff₀ hc).mpr
    have hE : Real.exp 1≤4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact (mul_le_mul hE hc₀ hc.le (by norm_num)).trans (by simpa using hLarge)
  have hlog (u e : ℝ) (hu : 0<u) (hu' : u≤|τ|+T+7) (he : 0<e) (he' : c≤e) :
      Real.log (16*((m:ℝ)+1)*u/e)≤L := by
    unfold L
    apply Real.log_le_log (by positivity)
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hu' (by positivity)) hc he'
  have hF : F≤C*L := by
    unfold F L
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.log_le_log (by positivity)
    apply (le_div_iff₀ hc).mpr
    calc
      _ ≤ (m:ℝ)*(|τ|+T+5)*1 := mul_le_mul_of_nonneg_left hc₀ (by positivity)
      _ ≤ _ := by
        rw [mul_one]
        gcongr <;> linarith
  have hG : G≤D*L := mul_le_mul_of_nonneg_left
    (hlog _ c₁ (by positivity) (by linarith) hc₁ hc₁') hD.le
  have hNear' := hNear m χ hp hχ τ T hT Snear (fun w hw => by
    change w∈S.filter (fun w => abs w.im∈Set.Icc (T-1) (T+2)) at hw
    obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hw
    obtain ⟨hr,_,hz⟩ := (hS w).mp hs
    have hR : w.re<1 := by
      by_contra! H'
      exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ)
        (show 1≤(w+(τ:ℂ)*I).re by simpa [Complex.mul_re] using H') hz
    exact ⟨by linarith [hr.1],hR,hz,hi.1,hi.2⟩)
  have hAll' := hAll m χ hp hχ τ T hT S (fun w hw => by
    obtain ⟨hr,hi,hz⟩ := (hS w).mp hw
    have hR : w.re<1 := by
      by_contra! H'
      exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ)
        (show 1≤(w+(τ:ℂ)*I).re by simpa [Complex.mul_re] using H') hz
    exact ⟨by linarith [hr.1],hR,hz,abs_le.mpr hi⟩)
  have hcNear : (Snear.card:ℝ)≤8*q*L := by
    refine hNear'.trans ?_
    unfold q
    have hh := mul_le_mul_of_nonneg_right
      (hlog (|τ|+(T+1)+4) c₂ (by positivity) (by linarith) hc₂ hc₂')
      (show 0≤(Real.log ((31/16)/(15/8)))⁻¹ by exact hq.le)
    simp only [div_eq_mul_inv] at *
    nlinarith only [hh]
  have hcAll : (S.card:ℝ)≤18*T*q*L := by
    refine hAll'.trans ?_
    have hh : Real.log (16*((m:ℝ)+1)*(|τ|+(T+3)+4)/c₃)*q≤L*q :=
      mul_le_mul_of_nonneg_right (hlog _ c₃ (by positivity) (by linarith) hc₃ hc₃') hq.le
    have hMul := mul_le_mul_of_nonneg_left hh (show 0≤(2*T+7)*2 by positivity)
    have hCoef := mul_le_mul_of_nonneg_right (show (2*T+7)*2≤18*T by linarith)
      (show 0≤L*q by positivity)
    unfold q at hMul hCoef ⊢
    simp only [div_eq_mul_inv] at hMul hCoef ⊢
    nlinarith only [hMul,hCoef]
  have hBh : Bh≤B*L^2 := by
    unfold Bh B
    rw [div_div_eq_mul_div,div_one]
    have hcnt : (Snear.card:ℝ)+2≤(8*q+2)*L := by linarith
    have htemp := mul_le_mul hG (mul_le_mul_of_nonneg_left hcnt (by norm_num : (0:ℝ)≤3))
      (show 0≤3*((Snear.card:ℝ)+2) by positivity) (show 0≤D*L by positivity)
    nlinarith only [hF,htemp,mul_nonneg hC.le (show 0≤L^2-L by nlinarith),
      mul_nonneg (show 0≤D*(36*(18*q+2)) by positivity) (sq_nonneg L)]
  have hBl : Bl≤B*T*L^2 := by
    unfold Bl B
    rw [div_div_eq_mul_div]
    have hcnt : (S.card:ℝ)+2≤(18*q+2)*T*L := by
      have hTL := mul_le_mul hT hL (by norm_num : (0:ℝ)≤1) hT₀.le
      nlinarith only [hcAll,hTL]
    have htemp := mul_le_mul hG (mul_le_mul_of_nonneg_left hcnt (by norm_num : (0:ℝ)≤3))
      (show 0≤3*((S.card:ℝ)+2) by positivity) (show 0≤D*L by positivity)
    have htemp' := mul_le_mul_of_nonneg_right htemp (show (0:ℝ)≤(1/12)⁻¹ by norm_num)
    simp only [div_eq_mul_inv] at *
    have hgap : 0≤T*L^2-L := by
      have h := mul_nonneg (sub_nonneg.mpr hT) (sq_nonneg L)
      have h' := mul_nonneg (sub_nonneg.mpr hL) (show 0≤L by linarith)
      nlinarith only [h,h']
    nlinarith only [hF,htemp',mul_nonneg hC.le hgap,
      mul_nonneg (show 0≤D*(3*(8*q+2)) by positivity) (show 0≤T*L^2 by positivity)]
  have hBh₀ : 0≤Bh := (norm_nonneg _).trans (hHoriz H (abs_of_pos hH₀) a ⟨hla.le,le_rfl⟩)
  have hBl₀ : 0≤Bl := (norm_nonneg _).trans (hVert 0 ⟨by linarith,hH₀.le⟩)
  obtain ⟨Z,hZ,hForm⟩ :=
    smoothHarperPositive_formula_error χ hχ τ hx hl₀ hla ha ha' hH₀ hBh₀ hBl₀ hBdry hHoriz hVert
  refine ⟨H,l,hH,hl,Z,hZ,hForm.trans ?_⟩
  have hRight :
      (2*x^a*(H*Real.log 2)⁻¹*(a*(Real.log 4+4)/(a-1))+
        (8*Real.log (2*x))*(2+2*(2*x/H)*(1+Real.log (2*x)))) ≤
      (2*x^a*(T*Real.log 2)⁻¹*(a*(Real.log 4+4)/(a-1))+
        (8*Real.log (2*x))*(2+2*(2*x/T)*(1+Real.log (2*x)))) := by
    have hlog : 0≤Real.log (2*x) := Real.log_nonneg (by linarith)
    have hlog2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
    gcongr <;> exact hH.1.le
  apply add_le_add hRight
  have hLeft : (x^l*Bl/l)*(2*H)≤8*B*x^((11/12):ℝ)*T^2*L^2 := by
    have hl' : (1:ℝ)/2≤l := by linarith [hl.1]
    have hH' : H≤2*T := by linarith [hH.2]
    have hx' := rpow_le_rpow_of_exponent_le hx hl.2.le
    calc
      _ ≤ (x^((11/12):ℝ)*(B*T*L^2)/(1/2))*(2*(2*T)) := by
        apply mul_le_mul _ (mul_le_mul_of_nonneg_left hH' (by norm_num))
          (by positivity) (by positivity)
        exact div_le_div₀ (by positivity) (mul_le_mul hx' hBl hBl₀ (by positivity)) (by norm_num) hl'
      _ = _ := by ring
  have hHor : 2*(x^a*Bh/H)*(a-l)≤4*B*(x^a/T)*L^2 := by
    have haL : a-l≤2 := by linarith
    calc
      _ ≤ 2*(x^a*(B*L^2)/T)*2 := by
        apply mul_le_mul _ haL (sub_nonneg.mpr hla.le) (by positivity)
        exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hBh (by positivity)) hT₀ hH.1.le) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ (8*B*x^((11/12):ℝ)*T^2*L^2+4*B*(x^a/T)*L^2)/(2*Real.pi) :=
      div_le_div_of_nonneg_right (add_le_add hLeft hHor) (by positivity)
    _ ≤ (8*B*x^((11/12):ℝ)*T^2*L^2+8*B*(x^a/T)*L^2)/(2*Real.pi) := by
      gcongr
      linarith
    _ = _ := by unfold A L; ring

end
end Patience.Sharp
