module
public import Patience.ButsonMajorTZLogWindow

/-! # Ramaré's source mean-square transfer with arbitrary discrete offset -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset Set MeasureTheory
open scoped FourierTransform
noncomputable section

private theorem gallagher_schwartz_norm_sq (F : SchwartzMap ℝ ℂ) :
    Integrable (fun x : ℝ => ‖F x‖^2) := by
  refine (F.integrable.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 F)).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ F x) (norm_nonneg _)

/-- Fixed-character, finite-coefficient mean square. The input is
the genuinely localized discrete sieve inequality. The result carries
its log gain intact and changes the offset B to B·max(T,3). -/
theorem smoothGallagher_mean_square_of_window {L A B T : ℝ}
    (hL : 0≤L) (hA : 0≤A) (hB : 0≤B) (_hT : 0≤T)
    (S : Finset ℕ) (hS : ∀ n∈S,0<n) (a χ : ℕ→ℂ)
    (hWindow : ∀ U V : ℝ, 0≤U → U≤V → ∀ c : ℕ→ℂ,
      L*‖∑ n∈S.filter (fun (n : ℕ) => U<(n:ℝ) ∧ (n:ℝ)≤V), c n*χ n‖^2≤
        A*(V-U+B)*∑ n∈S.filter (fun (n : ℕ) => U<(n:ℝ) ∧ (n:ℝ)≤V), ‖c n‖^2) :
    L*(∫ t in Icc (-T) T, ‖smoothGallagherDirichlet S (fun n => a n*χ n) t‖^2)≤
      (64*Real.pi)*A*∑ n∈S, ‖a n‖^2*((n:ℝ)+B*max T 3) := by
  let M := max T 3
  let δ := (4*Real.pi*M)⁻¹
  have hM : 0<M := (by norm_num : (0:ℝ)<3).trans_le (le_max_right _ _)
  have hδ : 0<δ := by unfold δ; positivity
  have hδ' : 4*Real.pi*δ≤1 := by
    unfold δ
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_mul_of_one_le_right (by positivity) ((by norm_num : (1:ℝ)≤3).trans (le_max_right _ _))
  have hScale : 4*Real.pi*M*δ=1 := mul_inv_cancel₀ (by positivity)
  let F := smoothGallagherKernel δ hδ
  let W := smoothGallagherWindow F S (fun n => a n*χ n)
  let P := smoothGallagherDirichlet S (fun n => a n*χ n)
  let k (n : ℕ) := A*((8*Real.pi)*δ*(n:ℝ)+B)*‖a n‖^2
  have hk (n : ℕ) : 0≤k n := by unfold k; positivity
  have hW := gallagher_schwartz_norm_sq W
  have hF := gallagher_schwartz_norm_sq F
  have hFour : Integrable (fun t : ℝ => ‖P t‖^2*‖(𝓕 F) t‖^2) := by
    have h := gallagher_schwartz_norm_sq (𝓕 W)
    exact h.congr (ae_of_all _ fun t => by
      change ‖(𝓕 W) t‖^2=_
      have hp : ((𝓕 W : SchwartzMap ℝ ℂ) t)=P t*((𝓕 F : SchwartzMap ℝ ℂ) t) :=
        smoothGallagherWindow_fourier F S (fun n => a n*χ n) t
      rw [hp,norm_mul,mul_pow])
  have hP : Continuous P := by unfold P smoothGallagherDirichlet; fun_prop
  have hPi : IntegrableOn (fun t : ℝ => ‖P t‖^2) (Icc (-T) T) :=
    (hP.norm.pow 2).integrableOn_Icc
  have hLow (t : ℝ) (ht : t∈Icc (-T) T) : δ/2≤‖(𝓕 F) t‖ := by
    apply smoothGallagherKernel_fourier_lower hδ
    have ht' := (abs_le.mpr ht).trans (le_max_left T 3)
    have hh := mul_le_mul_of_nonneg_left ht' (show 0≤2*Real.pi*δ by positivity)
    nlinarith only [hh,hScale]
  have hBefore : (δ/2)^2*(∫ t in Icc (-T) T, ‖P t‖^2) ≤
      ∫ t : ℝ, ‖P t‖^2*‖(𝓕 F) t‖^2 := by
    have hOn : (∫ t in Icc (-T) T, (δ/2)^2*‖P t‖^2) ≤
        ∫ t in Icc (-T) T, ‖P t‖^2*‖(𝓕 F) t‖^2 := by
      apply setIntegral_mono_on (hPi.const_mul _) hFour.integrableOn measurableSet_Icc
      intro t ht
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (show 0≤δ/2 by positivity) (hLow t ht) 2) (sq_nonneg ‖P t‖)
    have hRest := setIntegral_le_integral (s:=Icc (-T) T) hFour (ae_of_all _ fun _ => by positivity)
    rw [integral_const_mul] at hOn
    exact hOn.trans hRest
  have hPart (n : ℕ) : Integrable (fun x : ℝ =>
      k n*‖F (x-Real.log (n:ℝ)/(2*Real.pi))‖^2) := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (hF.comp_add_right (-(Real.log (n:ℝ)/(2*Real.pi)))).const_mul (k n)
  have hMany : Integrable (fun x : ℝ => ∑ n∈S,
      k n*‖F (x-Real.log (n:ℝ)/(2*Real.pi))‖^2) :=
    integrable_finsetSum _ fun n _ => hPart n
  have hAfter : L*(∫ x : ℝ, ‖W x‖^2)≤∑ n∈S,k n*(2*δ) := by
    calc
      _ = ∫ x : ℝ,L*‖W x‖^2 := (integral_const_mul _ _).symm
      _ ≤ ∫ x : ℝ,∑ n∈S,k n*‖F (x-Real.log (n:ℝ)/(2*Real.pi))‖^2 :=
        integral_mono (hW.const_mul L) hMany (smoothGallagher_window_pointwise hδ hδ' hA S hS a χ hWindow)
      _ = ∑ n∈S,k n*(∫ x : ℝ, ‖F x‖^2) := by
        rw [integral_finsetSum _ (fun n _ => hPart n)]
        apply sum_congr rfl
        intro n _
        rw [integral_const_mul]
        have hEq := integral_add_right_eq_self (μ:=(volume:Measure ℝ)) (fun x : ℝ => ‖F x‖^2)
          (-(Real.log (n:ℝ)/(2*Real.pi)))
        simp only [sub_eq_add_neg]
        rw [hEq]
      _ ≤ _ := sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (smoothGallagherKernel_norm_sq_integral hδ) (hk n)
  have hChain : (δ/2)^2*(L*(∫ t in Icc (-T) T, ‖P t‖^2))≤
      (δ/2)^2*((64*Real.pi)*A*∑ n∈S, ‖a n‖^2*((n:ℝ)+B*M)) := by
    calc
      _ = L*((δ/2)^2*(∫ t in Icc (-T) T, ‖P t‖^2)) := by ring
      _ ≤ L*(∫ t : ℝ, ‖P t‖^2*‖(𝓕 F) t‖^2) := mul_le_mul_of_nonneg_left hBefore hL
      _ = L*(∫ x : ℝ, ‖W x‖^2) := by rw [smoothGallagherWindow_parseval]
      _ ≤ ∑ n∈S,k n*(2*δ) := hAfter
      _ ≤ _ := by
        simp only [mul_sum]
        apply sum_le_sum
        intro n _
        have hh : 0≤B*‖a n‖^2*A*δ := by positivity
        have hs := congrArg (fun u : ℝ => 2*B*‖a n‖^2*A*δ*u) hScale
        unfold k
        nlinarith only [hh,hs]
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos (by positivity : 0<δ/2))).mp hChain

end
end Patience.Sharp
end
