module
public import Patience.ButsonMajorPerronShift
public import Patience.ButsonMajorPerronPolylogCount

/-! # Quantitative fixed-anchor count approximation for (4.19)–(4.20)

In the fixed polylog regime the previously checked short-Perron
error can absorb any fixed logarithmic power by choosing κ
large enough. The saddle-rectangle error is exponentially smaller.
-/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

private theorem exp_neg_scaled_sqrt_le_logpower {c L : ℝ} (hc : 0<c) (hL : 0<L)
    (A : ℕ) : exp (-c*√L) ≤ ((2*A).factorial:ℝ)/(c^(2*A)) / L^A := by
  have hs : 0<√L := sqrt_pos.mpr hL
  have hE := pow_div_factorial_le_exp (c*√L) (show 0≤c*√L by positivity) (2*A)
  have hf : 0<((2*A).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (2*A)
  have hk : 0<(c*√L)^(2*A)/((2*A).factorial:ℝ) := by positivity
  have h := inv_anti₀ hk hE
  rw [← exp_neg,← neg_mul,mul_pow,pow_mul (√L),Real.sq_sqrt hL.le] at h
  refine h.trans_eq ?_
  field_simp

/-- Actual common vertical line for the whole comparable-log window,
in the exact normalized scale used for the subsequent Abel step.
The error decays as any specified logarithmic power when the
friability exponent is sufficiently large. -/
theorem smoothPerronContour_polylog_common {κ A : ℕ} (hκ : 4*(A+1)≤κ)
    (hκ₈ : 8≤κ) {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ x t : ℝ, (N:ℝ)^δ≤t → t≤x → x≤N →
        let y := saddleCutoff κ N
        let a := smoothSaddle x y
        ‖smoothPerronContour t y a (log y)⁻¹-(friableCountReal t y:ℂ)‖ ≤
          C*(t/x)^a*friableCountReal x y/(log (N:ℝ))^A := by
  let L (N : ℕ) := log (N:ℝ)
  let y := saddleCutoff κ
  let B := 2*(A+1)
  have hk : (0:ℝ)<κ := by exact_mod_cast (show 0<κ by omega)
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto y atTop atTop := by
    change Tendsto (fun n => (L n)^κ) atTop atTop
    simpa only [Function.comp_def,rpow_natCast] using (tendsto_rpow_atTop hk).comp hL
  have hW : Tendsto (fun N => log (y N)) atTop atTop := tendsto_log_atTop.comp hY
  have hWL : ∀ᶠ N in atTop, log (y N)≤√(L N) := by
    have h := (isLittleO_log_rpow_atTop (show 0<(1/2:ℝ) by norm_num)).bound (c:=κ⁻¹)
      (by positivity : 0<(κ:ℝ)⁻¹)
    filter_upwards [hL.eventually h,hL.eventually_ge_atTop 1] with N hn hl
    have hl₀ : 0<L N := zero_lt_one.trans_le hl
    have hb : log (L N)≤(κ:ℝ)⁻¹*√(L N) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hl),
        ← sqrt_eq_rpow,abs_of_nonneg (sqrt_nonneg _)] using hn
    change log ((L N)^κ)≤_
    rw [log_pow]
    calc
      _ ≤ (κ:ℝ)*((κ:ℝ)⁻¹*√(L N)) := mul_le_mul_of_nonneg_left hb hk.le
      _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ hk.ne',one_mul]
  obtain ⟨b,hb,hS⟩ := smoothSaddle_polylog_window hκ₈ hδ
  obtain ⟨D,hD,hV⟩ := friableSaddleVariance_polylog_range (by omega : 2≤κ) hδ
  obtain ⟨K,hK,hE⟩ := smoothPerronContour_short_count_error (by norm_num : (0:ℝ)<1/2)
  let c : ℝ := 2/π^2/(1+(1-(2:ℝ)^(-(1/2:ℝ)))⁻¹^2)
  let d := c*δ/4
  let J := ((2*(A+1)).factorial:ℝ)/(d^(2*(A+1)))
  let R := 2*√(2*π*D)
  have hc : 0<c := by unfold c; positivity
  have hd : 0<d := by unfold d; positivity
  have hJ : 0<J := by unfold J; positivity
  have hR : 0<R := by unfold R; positivity
  let C := (K+2/π*J)*R
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hS,hV,hWL,hY.eventually_ge_atTop 2,hW.eventually_ge_atTop 1,
    hY.eventually (smoothPerronEuler_restricted_long hb 1),hL.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ),friableCountReal_polylog_comparable hκ₈ hδ hδ₁]
    with N hn hV hwl hy hw hζ hLN hn₂ hΨ x t ht₁ htx hx₂
  let Y := y N
  let W := log Y
  let a := smoothSaddle x Y
  let f := smoothSaddle t Y
  let T := (L N)^B
  let M := t^a*friableRealZeta Y a
  have hN : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have ht : 1<t := (one_lt_rpow hN hδ).trans_le ht₁
  have hx : 1<x := ht.trans_le htx
  have hX := zero_lt_one.trans hx
  have hT₀ : 0<t := zero_lt_one.trans ht
  have hL₀ : 0<L N := zero_lt_one.trans_le hLN
  have hW₀ : 0<W := zero_lt_one.trans_le hw
  obtain ⟨ha₁,ha_b⟩ := hn x (ht₁.trans htx) hx₂
  obtain ⟨hf₁,hf_b⟩ := hn t ht₁ (htx.trans hx₂)
  have ha : 0<a := (by norm_num : (0:ℝ)<1/2).trans_le ha₁
  have hf : 0<f := (by norm_num : (0:ℝ)<1/2).trans_le hf₁
  have haf : a≤f := smoothSaddle_antitone_first ht htx hy
  have hM : 0<M := mul_pos (rpow_pos_of_pos hT₀ a) (friableRealZeta_pos Y ha)
  have hMmin : t^f*friableRealZeta Y f≤M := friableSaddleNumerator_min ht hy ha
  have hT : 1≤T := one_le_pow₀ hLN
  have hTd : 0<√T := sqrt_pos.mpr (zero_lt_one.trans_le hT)
  have hTroot : √T=(L N)^(A+1) := by
    unfold T B
    rw [Nat.mul_comm 2,pow_mul,Real.sqrt_sq (by positivity)]
  have hTy : T^2≤Y := by
    have hK : B*2≤κ := by dsimp [B]; omega
    unfold T Y y saddleCutoff
    rw [← pow_mul]
    exact pow_le_pow_right₀ hLN hK
  have hdamp (v : ℝ) (hv₁ : W⁻¹≤|v|) (hv₂ : |v|≤T) :
      ‖smoothPerronEuler Y (smoothPerronLine f v)‖≤Y⁻¹*friableRealZeta Y f := by
    simpa only [smoothPerronLine,rpow_neg_one,mul_comm] using
      hζ f v hf hf_b hv₁ (hv₂.trans (Real.le_sqrt_of_sq_le hTy))
  have hlocal := hE t Y f T (Y⁻¹) hT₀ hy hw hf₁ (hf_b.trans hb.le) hT
    (inv_nonneg.mpr (by linarith)) (inv_anti₀ (by positivity) hTy) hdamp
  have hLx : log x≤L N := log_le_log hX hx₂
  have hLt : δ*L N≤log t := by
    have h := log_le_log (rpow_pos_of_pos (zero_lt_one.trans hN) δ) ht₁
    rwa [log_rpow (zero_lt_one.trans hN)] at h
  have hW_L : W≤L N := hwl.trans ((sqrt_le_left hL₀.le).mpr (le_self_pow₀ hLN (by decide)))
  have hvM : friableSaddleVariance Y a≤D*(L N)^2 := by
    calc
      _ ≤ D*log x*W := (hV x (ht₁.trans htx) hx₂).2
      _ ≤ D*L N*L N := mul_le_mul
        (mul_le_mul_of_nonneg_left hLx hD.le) hW_L hW₀.le (by positivity)
      _ = _ := by ring
  have hvF : δ*L N*W/4≤smoothPerronRealVariance Y f := by
    rw [smoothPerronRealVariance_eq_friableSaddleVariance]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hLt hW₀.le)
      (by norm_num)).trans (hV t ht₁ (htx.trans hx₂)).1
  have hsqrt : √(2*π*friableSaddleVariance Y a)≤√(2*π*D)*L N := by
    have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvM (by positivity : 0≤2*π))
    rw [show 2*π*(D*L N^2)=(2*π*D)*L N^2 by ring,Real.sqrt_mul (by positivity : 0≤2*π*D),
      Real.sqrt_sq hL₀.le] at h
    exact h
  have hMupper : M≤R*(t/x)^a*friableCountReal x Y*L N := by
    have he : t^a=(t/x)^a*x^a := by rw [div_rpow hT₀.le hX.le,div_mul_cancel₀ _ (rpow_pos_of_pos hX _).ne']
    have hp : 0<a*√(2*π*friableSaddleVariance Y a) := by
      have hp := friableSaddleVariance_pos hy ha
      positivity
    have H : friableSaddleMainModel x Y≤2*friableCountReal x Y := (hΨ x (ht₁.trans htx) hx₂).2
    unfold friableSaddleMainModel at H
    have H' := (div_le_iff₀ hp).mp H
    have hΨ₀ : 0≤friableCountReal x Y := by unfold friableCountReal; positivity
    unfold M
    rw [he,mul_assoc]
    calc
      _ ≤ (t/x)^a*(2*friableCountReal x Y*(a*√(2*π*friableSaddleVariance Y a))) :=
        mul_le_mul_of_nonneg_left H' (by positivity)
      _ ≤ (t/x)^a*(2*friableCountReal x Y*(√(2*π*D)*L N)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_of_le_one_left (sqrt_nonneg _) (ha_b.trans hb.le)).trans hsqrt
      _ = _ := by unfold R; ring
  have hGaussian : exp (-c*W⁻¹^2*smoothPerronRealVariance Y f)≤J/(L N)^(A+1) := by
    have H := exp_neg_scaled_sqrt_le_logpower hd hL₀ (A+1)
    refine (le_trans ?_ H)
    apply exp_le_exp.mpr
    have hlow : d*√(L N)≤c*W⁻¹^2*smoothPerronRealVariance Y f := by
      have h2 := mul_le_mul_of_nonneg_left hwl (sqrt_nonneg (L N))
      rw [← pow_two,Real.sq_sqrt hL₀.le] at h2
      have h3 : d*√(L N) ≤ c*(δ*L N*W/4)/(W^2) := by
        unfold d
        apply (le_div_iff₀ (by positivity : 0<W^2)).mpr
        have k := mul_le_mul_of_nonneg_left h2 (show 0≤c*δ*W/4 by positivity)
        convert k using 1 <;> ring
      calc
        _ ≤ _ := h3
        _ ≤ c*smoothPerronRealVariance Y f/(W^2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvF hc.le) (sq_nonneg _)
        _ = _ := by ring
    linarith only [hlow]
  have hshift := smoothPerronContour_shift_to_anchor ht htx hy (by norm_num : (0:ℝ)<1/2) ha₁
  have hpref : (f-a)/(π*a)≤2/π := by
    have hh : (0:ℝ)≤f-a := sub_nonneg.mpr haf
    have hsmall : f-a≤1 := by linarith [hf_b.trans hb.le]
    calc
      _ ≤ 1/(π*a) := div_le_div_of_nonneg_right hsmall (by positivity)
      _ ≤ 1/(π*(1/2:ℝ)) := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left ha₁ pi_pos.le)
      _ = _ := by ring
  have h0 : 0≤J/(L N)^(A+1) := by positivity
  have hsh : ‖smoothPerronContour t Y f W⁻¹-smoothPerronContour t Y a W⁻¹‖≤
      (2/π*J)*M/(L N)^(A+1) := by
    refine hshift.trans ?_
    change ((f-a)/(π*a))*M*exp (-c*W⁻¹^2*smoothPerronRealVariance Y f)≤_
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hpref hM.le) hGaussian (exp_pos _).le
      (by positivity)).trans_eq ?_
    ring
  have hLo : ‖smoothPerronContour t Y f W⁻¹-(friableCountReal t Y:ℂ)‖≤
      K*M/(L N)^(A+1) := by
    refine hlocal.trans ?_
    rw [hTroot]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMmin hK.le) (by positivity)
  have he := norm_sub_le
    (smoothPerronContour t Y a W⁻¹-smoothPerronContour t Y f W⁻¹)
    ((friableCountReal t Y:ℂ)-smoothPerronContour t Y f W⁻¹)
  change ‖smoothPerronContour t Y a W⁻¹-(friableCountReal t Y:ℂ)‖≤_
  calc
    _ ≤ ‖smoothPerronContour t Y f W⁻¹-smoothPerronContour t Y a W⁻¹‖+
        ‖smoothPerronContour t Y f W⁻¹-(friableCountReal t Y:ℂ)‖ := by
      simpa only [sub_sub_sub_cancel_right,norm_sub_rev] using he
    _ ≤ (2/π*J+K)*M/(L N)^(A+1) := (add_le_add hsh hLo).trans_eq (by ring)
    _ ≤ (2/π*J+K)*(R*(t/x)^a*friableCountReal x Y*L N)/(L N)^(A+1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMupper (by positivity)) (by positivity)
    _ = _ := by
      change _ = C*(t/x)^a*friableCountReal x Y/(L N)^A
      unfold C
      rw [pow_succ]
      field_simp
      ring

end
end Patience.Sharp
