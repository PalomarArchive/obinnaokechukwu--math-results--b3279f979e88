module
public import Patience.ButsonMajorHarperNormalShift
public import Patience.ButsonMajorHarperNormalMangoldt
public import Patience.ButsonMinorPointCharacterExceptionalRelative

/-! # Fixed-polylog normal-character contour consequence of Harper §3.1

The error terms of the actual shifted contour have the needed exponent.
The remaining analytic premise is a bound on the actual finite Mangoldt
sum at every point of the short rectangle, not a smooth-character
cancellation or contour hypothesis. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Set Filter
open scoped Topology
noncomputable section

private theorem normal_general_polylog_saving {c : ℝ} (hc : 0<c) {κ : ℕ} (hκ : 0<κ) (A : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ u : ℝ, l/2≤u →
      exp (-(c/log (l^κ))*u/2)≤(l^A)⁻¹ := by
  have hk : (0:ℝ)<κ := by exact_mod_cast hκ
  have hh := (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).eventually_ge_atTop
    (64*(A:ℝ)*(κ:ℝ)/c)
  filter_upwards [eventually_ge_atTop (2:ℝ),hh] with l hl hR u hu
  have hl₀ : 0<l := by linarith
  have hL : 0<log l := log_pos (by linarith)
  have hK : 0<log (l^κ) := by rw [log_pow]; positivity
  have hlog := log_le_rpow_div hl₀.le (show (0:ℝ)<1/4 by norm_num)
  have hlog₂ : (log l)^2≤16*l^((1/2:ℝ)) := by
    refine (pow_le_pow_left₀ hL.le hlog 2).trans_eq ?_
    rw [div_pow,← rpow_mul_natCast hl₀.le]
    norm_num
    ring
  have hS : 64*(A:ℝ)*(κ:ℝ)*l^((1/2:ℝ))≤c*l := by
    have H := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hR)
      (rpow_nonneg hl₀.le (1/2:ℝ))
    convert H using 1
    calc
      c*l = c*l^((1/2:ℝ)+1/2) := by norm_num
      _ = l^((1/2:ℝ))*c*l^((1/2:ℝ)) := by rw [rpow_add hl₀]; ring
  have hE : 4*(A:ℝ)*(log (l^κ))*log l≤c*l := by
    rw [log_pow]
    calc
      _ = (4*(A:ℝ)*(κ:ℝ))*(log l)^2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hlog₂ (by positivity)).trans
        ((show (4*(A:ℝ)*(κ:ℝ))*(16*l^((1/2:ℝ)))=64*(A:ℝ)*(κ:ℝ)*l^((1/2:ℝ)) by ring).le.trans hS)
  have H : (A:ℝ)*log l≤(c/log (l^κ))*u/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hK).mpr
    have he := mul_le_mul_of_nonneg_left hu hc.le
    nlinarith only [hE,he]
  rw [← exp_log (pow_pos hl₀ A),← exp_neg,log_pow l A]
  exact exp_le_exp.mpr (by linarith)

/-- Harper's normal-character contour at the common wave and moment height, for any fixed H. A bound for the actual finite Mangoldt sum on the short shifted
 strip suffices; all tuning and contour errors are proved. -/
theorem smoothCharacterContour_normal_polylog_of_mangoldt {κ H : ℕ}
    (hκ : 9≤κ) {c : ℝ} (hc : 0<c) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let L := log (N:ℝ)
      let y := saddleCutoff κ N
      let T := L^(2*(4*H+2))
      ∀ x : ℝ, (N:ℝ)^((1:ℝ)/2)≤x → x≤N →
        ∀ (m : ℕ) (χ : DirichletCharacter ℂ m),
          (∀ r ∈ Ico (smoothSaddle x y-c/log y) (smoothSaddle x y),
            ∀ t ∈ Icc (-T) T,
              ‖smoothCharacterMangoldtMoment y χ (smoothPerronLine r t)‖≤log x/4) →
          ‖smoothCharacterContour x y (smoothSaddle x y) T χ‖≤
            C*friableCountReal x y/L^(4*H+1) := by
  have hκ₀ : 0<κ := by omega
  let P := 2*(4*H+2)
  let R := 4*H+1
  let A := P+R+1
  have hK : (0:ℝ)<κ := by exact_mod_cast hκ₀
  obtain ⟨b,hb,hWin⟩ := smoothSaddle_polylog_window (by omega : 8≤κ) (show (0:ℝ)<1/2 by norm_num)
  obtain ⟨B,hB,hNum⟩ := smoothPerronNumerator_polylog_le_count (by omega : 8≤κ)
    (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  obtain ⟨D,hD,hM⟩ := smoothCharacterLogSlope_le_mangoldt
  let L (N : ℕ) := log (N:ℝ)
  let Y (N : ℕ) := saddleCutoff κ N
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto Y atTop atTop := (tendsto_pow_atTop (by omega : κ≠0)).comp hL
  have hLog : Tendsto (fun N => log (Y N)) atTop atTop := tendsto_log_atTop.comp hY
  have hα : (7/8:ℝ)<1-1/(κ:ℝ) := by
    have hk : (9:ℝ)≤κ := by exact_mod_cast hκ
    have H := (div_lt_iff₀ hK).mpr (show (1:ℝ)<(1/8)*(κ:ℝ) by linarith)
    linarith
  refine ⟨3*B/π,by positivity,?_⟩
  filter_upwards [hWin,hNum,hL.eventually (normal_general_polylog_saving hc hκ₀ A),
    hY.eventually_ge_atTop 2,hL.eventually_ge_atTop 2,hL.eventually_ge_atTop (8*D),
    hLog.eventually_ge_atTop (8*c),eventually_ge_atTop (2:ℕ),
    smoothSaddle_eventually_lower_test hκ₀ (by norm_num : (0:ℝ)<7/8) hα]
    with N hWin hNum hSave hY₂ hL₂ hLD hLogD hN hLower
  dsimp only
  intro x hxL hxU m χ hMan
  let l := L N
  let y := Y N
  let T := l^P
  let a := smoothSaddle x y
  let d := c/log y
  have hl : 0<l := by linarith
  have hl₁ : 1≤l := by linarith
  have hT : 0<T := pow_pos hl _
  have hLogy : 0<log y := hc.trans_le (by linarith)
  have hd : 0<d := div_pos hc hLogy
  have hd₁ : d≤1/8 := (div_le_iff₀ hLogy).mpr (by linarith)
  have hN₁ : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hx : 1<x := (one_lt_rpow hN₁ (show (0:ℝ)<1/2 by norm_num)).trans_le hxL
  have hxu : l/2≤log x := by
    have H := log_le_log (rpow_pos_of_pos (zero_lt_one.trans hN₁) _) hxL
    rw [log_rpow (zero_lt_one.trans hN₁)] at H
    simpa only [l,L,div_eq_mul_inv,mul_comm,one_mul] using H
  have ha : (7/8:ℝ)≤a := hLower.trans (smoothSaddle_antitone_first hx hxU hY₂)
  have hab : a-d≤a := sub_le_self _ hd.le
  have ha₀ : 0<a-d := by linarith
  have hs (r : ℝ) (hr : r∈Ico (a-d) a) (t : ℝ) (ht : t∈Icc (-T) T) :
      ‖smoothCharacterLogSlope y χ (smoothPerronLine r t)‖≤log x/2 := by
    have hr₀ : (3/4:ℝ)≤(smoothPerronLine r t).re := by
      simp only [smoothPerronLine,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
        Complex.I_re,Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
      linarith [hr.1]
    have hB₀ := hM y m χ (smoothPerronLine r t) hY₂ hr₀
    linarith [hB₀,hMan r hr t ht]
  have h := smoothCharacterContour_le_of_horizontal_slope χ hx.le ha₀ hab hT hs
  rw [show a-(a-d)=d by ring] at h
  have hE := hSave (log x) hxu
  have hV : T/(a-d)*exp (-d*log x/2)≤2/l^(R+1) := by
    have hd₂ : (1/2:ℝ)≤a-d := by linarith
    calc
      _ ≤ (T/(1/2))*((l^A)⁻¹) := by
        apply mul_le_mul _ hE (exp_pos _).le (by positivity)
        exact div_le_div_of_nonneg_left hT.le (by norm_num) hd₂
      _ = 2/l^(R+1) := by
        unfold T
        rw [show A=P+(R+1) by unfold A; omega,pow_add]
        field_simp
  have hH : d/T≤1/l^(R+1) := by
    have hpow : l^(R+1)≤T := pow_le_pow_right₀ hl₁ (by unfold R P; omega)
    exact div_le_div₀ (by norm_num) (by linarith) (pow_pos hl _) hpow
  have hF : 0≤friableCountReal x y := by unfold friableCountReal; positivity
  have hN' := hNum x hxL hxU
  calc
    _ ≤ (x^a*friableRealZeta y a)/π*(T/(a-d)*exp (-d*log x/2)+d/T) := h
    _ ≤ (B*friableCountReal x y*l)/π*(2/l^(R+1)+1/l^(R+1)) := by
      apply mul_le_mul (div_le_div_of_nonneg_right hN' pi_pos.le)
        (add_le_add hV hH) (by positivity) (by positivity)
    _ = _ := by
      change _ = (3*B/π)*friableCountReal x y/l^R
      rw [pow_succ]
      field_simp
      ring

end
end Patience.Sharp
