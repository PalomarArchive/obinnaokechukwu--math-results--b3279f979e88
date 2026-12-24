module
public import Patience.ButsonMajorPerronMellinTail
public import Patience.ButsonMajorPerronWeightedError

/-! # The actual wave reduced to the full weighted saddle contour -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

private theorem circleWave_le_friableCount (x y δ : ℝ) :
    ‖smoothCircleWave ⌊x⌋₊ y δ‖≤friableCountReal x y := by
  unfold smoothCircleWave friableCountReal
  refine (norm_sum_le _ _).trans_eq ?_
  have he (v : ℝ) : ‖smoothCircleChar v‖=1 := by
    simp [smoothCircleChar,Complex.norm_exp,Complex.mul_re]
  simp only [he,Finset.sum_const, nsmul_eq_mul,mul_one]

/-- Actual degree-one wave versus the full signed Mellin contour.
There is no omitted low-frequency or small-argument integral.
The remaining estimate for Proposition 4.5 is evaluation of this
retained full weighted contour at the saddle with relative 1/u. -/
theorem smoothPerronFullWeightedContour_polylog_wave_error {κ A : ℕ}
    (hκ : 4*(A+1)≤κ) (hκ₈ : 8≤κ) {δ₀ : ℝ} (hδ₀ : 0<δ₀) (hδ₁ : δ₀≤1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ x δ : ℝ, (N:ℝ)^δ₀≤x → x≤N →
        let y := saddleCutoff κ N
        let a := smoothSaddle x y
        ‖smoothCircleWave ⌊x⌋₊ y δ-smoothPerronFullWeightedContour x y a (log y)⁻¹ δ‖ ≤
          C*(1+|δ| * x)*friableCountReal x y/(log (N:ℝ))^A := by
  have hd : 0<δ₀/2 := by positivity
  have hd₁ : δ₀/2≤1 := by linarith
  obtain ⟨B,hB,hW⟩ := smoothPerronWeightedContour_polylog_wave_error hκ hκ₈ hd hd₁
  obtain ⟨b,hb,hS⟩ := smoothSaddle_polylog_window hκ₈ hδ₀
  obtain ⟨D,hD,hV⟩ := friableSaddleVariance_polylog_range (by omega : 2≤κ) hδ₀
  let R := 2*√(2*π*D)
  let C := (2+2*π)*B + (1+2/π)*R
  have hR : 0<R := by unfold R; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have hk : (0:ℝ)<κ := by exact_mod_cast (show 0<κ by omega)
  let L (n : ℕ) := log (n:ℝ)
  let y := saddleCutoff κ
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto y atTop atTop := by
    change Tendsto (fun n => (L n)^κ) atTop atTop
    simpa only [Function.comp_def,rpow_natCast] using (tendsto_rpow_atTop hk).comp hL
  have hLogY : ∀ᶠ n in atTop, log (y n)≤L n := by
    have h := (isLittleO_log_id_atTop).bound (c:=(κ:ℝ)⁻¹) (by positivity)
    filter_upwards [hL.eventually h,hL.eventually_ge_atTop 1] with n hn hl
    have hl₀ : 0<L n := zero_lt_one.trans_le hl
    have hn' : log (L n)≤(κ:ℝ)⁻¹*(L n) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hl),abs_of_pos hl₀,id_eq] using hn
    change log ((L n)^κ)≤_
    rw [log_pow]
    exact (mul_le_mul_of_nonneg_left hn' hk.le).trans_eq
      (by rw [← mul_assoc,mul_inv_cancel₀ hk.ne',one_mul])
  have hTiny : ∀ᶠ n : ℕ in atTop, (L n)^(A+1)≤(n:ℝ)^(δ₀/4) := by
    have h := (isLittleO_log_rpow_rpow_atTop (A+1:ℝ) (by positivity : 0<δ₀/4)).bound
      (c:=1) (by norm_num)
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h,hL.eventually_ge_atTop 1]
      with n hn hl
    have hl₀ : 0<L n := zero_lt_one.trans_le hl
    change ‖(L n)^((A:ℝ)+1)‖ ≤ 1*‖(n:ℝ)^(δ₀/4)‖ at hn
    rw [← Nat.cast_succ,Real.rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hl₀.le _),abs_of_nonneg (rpow_nonneg n.cast_nonneg _),one_mul] at hn
    exact hn
  filter_upwards [hW,hS,hV,hLogY,hTiny,hY.eventually_ge_atTop 2,
    (tendsto_log_atTop.comp hY).eventually_ge_atTop 1,hL.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ),friableCountReal_polylog_comparable hκ₈ hδ₀ hδ₁]
    with N hW hS hV hLy hTiny hy hW₁ hLN hN₂ hΨ x δ hx₁ hx₂
  let Y := y N
  let H := (log Y)⁻¹
  let a := smoothSaddle x Y
  let r := (N:ℝ)^(δ₀/2)
  let F := friableCountReal x Y
  let M := r^a*friableRealZeta Y a
  let Q := 1+|δ| * x
  have hN : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN₀ := zero_lt_one.trans hN
  have hx : 1<x := (one_lt_rpow hN hδ₀).trans_le hx₁
  have hx₀ := zero_lt_one.trans hx
  have hr : 0<r := rpow_pos_of_pos hN₀ _
  have hrx : r≤x := (rpow_le_rpow_of_exponent_le hN.le (by linarith : δ₀/2≤δ₀)).trans hx₁
  have hWY : 1≤log Y := hW₁
  have hlogY : 0<log Y := zero_lt_one.trans_le hWY
  have hZ : 0≤H := inv_nonneg.mpr hlogY.le
  have hZ₁ : H≤1 := (inv_le_one₀ hlogY).mpr hWY
  have hF : 0≤F := by unfold F friableCountReal; positivity
  have ha₁ := (hS x hx₁ hx₂).1
  have ha₀ : 0<a := (by norm_num : (0:ℝ)<1/2).trans_le ha₁
  have ha₂ := (hS x hx₁ hx₂).2.trans hb.le
  have hL₀ : 0<L N := zero_lt_one.trans_le hLN
  have hQ : 0<Q := by unfold Q; positivity
  have hM : 0≤M := mul_nonneg (rpow_nonneg hr.le _) (friableRealZeta_pos Y ha₀).le
  have hVX : friableSaddleVariance Y a≤D*(L N)^2 := by
    calc
      _ ≤ D*log x*log Y := (hV x hx₁ hx₂).2
      _ ≤ D*L N*L N := mul_le_mul
        (mul_le_mul_of_nonneg_left (log_le_log hx₀ hx₂) hD.le) hLy hlogY.le (by positivity)
      _ = _ := by ring
  have hSqrt : √(2*π*friableSaddleVariance Y a) ≤ √(2*π*D)*L N := by
    have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVX (by positivity : 0≤2*π))
    rw [show 2*π*(D*L N^2)=(2*π*D)*L N^2 by ring,Real.sqrt_mul (by positivity : 0≤2*π*D),
      Real.sqrt_sq hL₀.le] at h
    exact h
  have hA : x^a*friableRealZeta Y a≤R*F*L N := by
    have hv := friableSaddleVariance_pos hy ha₀
    have H : friableSaddleMainModel x Y≤2*F := (hΨ x hx₁ hx₂).2
    unfold friableSaddleMainModel at H
    have H' := (div_le_iff₀ (by positivity : 0<a*√(2*π*friableSaddleVariance Y a))).mp H
    calc
      _ ≤ 2*F*(a*√(2*π*friableSaddleVariance Y a)) := H'
      _ ≤ 2*F*(√(2*π*D)*L N) := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (sqrt_nonneg _) ha₂).trans hSqrt) (by positivity)
      _ = _ := by unfold R; ring
  have hrr : r/x≤(N:ℝ)^(-(δ₀/2)) := by
    calc
      _ ≤ r/(N:ℝ)^δ₀ := div_le_div_of_nonneg_left hr.le (rpow_pos_of_pos hN₀ _) hx₁
      _ = _ := by unfold r; rw [← rpow_sub hN₀]; congr 1; ring
  have hpow : (r/x)^a≤((N:ℝ)^(δ₀/4))⁻¹ := by
    have hU : r/x≤1 := (div_le_one hx₀).mpr hrx
    calc
      _ ≤ (r/x)^(1/2:ℝ) := rpow_le_rpow_of_exponent_ge (by positivity) hU ha₁
      _ ≤ ((N:ℝ)^(-(δ₀/2)))^(1/2:ℝ) := rpow_le_rpow (by positivity) hrr (by norm_num)
      _ = _ := by rw [← rpow_mul hN₀.le,← rpow_neg hN₀.le]; congr 1; ring
  have hMbound : M≤R*F/(L N)^A := by
    have he : M=(r/x)^a*(x^a*friableRealZeta Y a) := by
      unfold M
      rw [div_rpow hr.le hx₀.le,← mul_assoc,div_mul_cancel₀ _ (rpow_pos_of_pos hx₀ _).ne']
    rw [he]
    calc
      _ ≤ ((N:ℝ)^(δ₀/4))⁻¹*(R*F*L N) :=
        mul_le_mul hpow hA (mul_pos (rpow_pos_of_pos hx₀ _) (friableRealZeta_pos Y ha₀)).le (by positivity)
      _ ≤ ((L N)^(A+1))⁻¹*(R*F*L N) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hTiny) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp
  have hLow : ‖smoothCircleWave ⌊r⌋₊ Y δ‖≤M :=
    (circleWave_le_friableCount r Y δ).trans (friableCountReal_le_rankin hr ha₀)
  have hp : H/π/a≤2/π := by
    have h := mul_le_mul hZ₁ (inv_anti₀ (by norm_num : (0:ℝ)<1/2) ha₁)
      (inv_nonneg.mpr ha₀.le) (by norm_num : (0:ℝ)≤1)
    calc
      _ = (H*a⁻¹)/π := by ring
      _ ≤ (1*(1/2:ℝ)⁻¹)/π := div_le_div_of_nonneg_right h pi_pos.le
      _ = _ := by norm_num
  have hTail : ‖smoothPerronFullWeightedContour x Y a H δ-
      smoothPerronWeightedContour r x Y a H δ‖≤(2/π)*M := by
    refine (smoothPerronFullWeightedContour_sub_truncated hr.le hrx hx₀ ha₀ hZ).trans ?_
    calc
      _ = (H/π/a)*M := by unfold M; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp hM
  have hWerr := hW r x δ (le_rfl : (N:ℝ)^(δ₀/2)≤r) hrx hx₂
  have hLerr : ‖smoothCircleWave ⌊x⌋₊ Y δ-smoothCircleWave ⌊r⌋₊ Y δ-
      smoothPerronWeightedContour r x Y a H δ‖ ≤
      ((2+2*π)*B)*Q*F/(L N)^A := by
    refine hWerr.trans ?_
    have hfreq : 2+2*π*|δ| * (x-r)≤(2+2*π)*Q := by
      unfold Q
      have h := mul_le_mul_of_nonneg_left
        (show x-r≤x by linarith) (by positivity : 0≤2*π*|δ|)
      nlinarith only [h,mul_nonneg (abs_nonneg δ) hx₀.le,pi_pos]
    calc
      _ ≤ ((2+2*π)*Q)*(B*F/(L N)^A) := mul_le_mul_of_nonneg_right hfreq (by positivity)
      _ = _ := by ring
  have hDrop : (1+2/π)*M ≤ ((1+2/π)*R)*Q*F/(L N)^A := by
    have h1 : 1≤Q := by unfold Q; nlinarith [mul_nonneg (abs_nonneg δ) hx₀.le]
    calc
      _ ≤ (1+2/π)*(R*F/(L N)^A) := mul_le_mul_of_nonneg_left hMbound (by positivity)
      _ ≤ Q*((1+2/π)*(R*F/(L N)^A)) := le_mul_of_one_le_left (by positivity) h1
      _ = _ := by ring
  have hs : smoothCircleWave ⌊x⌋₊ Y δ-smoothPerronFullWeightedContour x Y a H δ =
      (smoothCircleWave ⌊x⌋₊ Y δ-smoothCircleWave ⌊r⌋₊ Y δ-
        smoothPerronWeightedContour r x Y a H δ) +
      (smoothCircleWave ⌊r⌋₊ Y δ-(smoothPerronFullWeightedContour x Y a H δ-
        smoothPerronWeightedContour r x Y a H δ)) := by ring
  change ‖smoothCircleWave ⌊x⌋₊ Y δ-smoothPerronFullWeightedContour x Y a H δ‖≤C*Q*F/(L N)^A
  rw [hs]
  refine (norm_add_le _ _).trans ?_
  have hdropN := (norm_sub_le _ _).trans (add_le_add hLow hTail)
  exact (add_le_add hLerr (hdropN.trans (by
    calc
      _ = (1+2/π)*M := by ring
      _ ≤ _ := hDrop))).trans_eq (by
        unfold C
        ring)

end
end Patience.Sharp
