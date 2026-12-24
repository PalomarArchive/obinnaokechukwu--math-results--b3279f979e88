module
public import Patience.ButsonMajorPerronMellinCentralIntegral

/-! # Restricted degree-one Proposition 4.5 with its actual 1/u rate -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- Drappeau–Shao Proposition 4.5 at degree one in the fixed-polylog
window needed for low-height major arcs. The source-scale relative
(Q^{-alpha+arepsilon}/u) bound holds on both signed sides,
with the actual count, actual coefficient, and actual saddle.
The source's secondary error is absorbed using a sufficiently
large fixed friability exponent. -/
theorem smoothCircleWave_polylog_origin_asymptotic {κ D : ℕ}
    (hκ : 4*(2*D+2)≤κ) (hκ₈ : 8≤κ) {d ε : ℝ}
    (hd : 0<d) (hd₁ : d≤1) (hε : 0<ε) (hε₁ : ε<1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ x δ : ℝ, (N:ℝ)^d≤x → x≤N → 1+|δ| * x≤(log (N:ℝ))^D →
        let y := saddleCutoff κ N
        let a := smoothSaddle x y
        ‖smoothCircleWave ⌊x⌋₊ y δ-(friableCountReal x y:ℂ)*smoothArchWave a (δ*x)‖ ≤
          C*friableCountReal x y*(1+|δ| * x)^(ε-a)*(log y/log x) := by
  let A := 2*D+1
  have hκ' : 4*(A+1)≤κ := by unfold A; omega
  obtain ⟨B,hB,hW⟩ := smoothPerronFullWeightedContour_polylog_wave_error (A:=A) hκ' hκ₈ hd hd₁
  obtain ⟨K,hK,hG⟩ := smoothPerronFullWeightedContour_sub_central_factor hε hε₁
  obtain ⟨P,hP,hE⟩ := smoothPerronContour_polylog_common (A:=A) hκ' hκ₈ hd hd₁
  obtain ⟨J,hJ,hΦ⟩ := smoothMellinWave_oscillatory_two_derivatives hε hε₁
  obtain ⟨b,hb,hS⟩ := smoothSaddle_polylog_window hκ₈ hd
  obtain ⟨M,_,hV⟩ := friableSaddleVariance_polylog_range (by omega : 2≤κ) hd
  let C := B+8*K+J*P
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have hL : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto (saddleCutoff κ) atTop atTop := by
    have hk : (0:ℝ)<κ := by exact_mod_cast (show 0<κ by omega)
    unfold saddleCutoff
    simpa only [Function.comp_def,rpow_natCast] using (tendsto_rpow_atTop hk).comp hL
  filter_upwards [hW,hE,hS,hV,hY.eventually_ge_atTop 2,
    (tendsto_log_atTop.comp hY).eventually_ge_atTop 1,hL.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ),friableCountReal_polylog_comparable hκ₈ hd hd₁]
    with N hW hE hS hV hy hly hL₁ hN hΨ x δ hx₁ hx₂ hQ
  let y := saddleCutoff κ N
  let a := smoothSaddle x y
  let V := smoothPerronRealVariance y a
  let H := (log y)⁻¹
  let W := smoothPerronFullWeightedContour x y a H δ
  let E := smoothPerronContour x y a H
  let Φ := smoothMellinWave (δ*x) (a:ℂ)
  let F := friableCountReal x y
  let Q := 1+|δ| * x
  let L := log (N:ℝ)
  let U := log y/log x
  have hx : 1<x := (one_lt_rpow (by exact_mod_cast (show 1<N by omega)) hd).trans_le hx₁
  have hx₀ := zero_lt_one.trans hx
  have hX : 0<log x := log_pos hx
  have hyL : 1≤log y := hly
  have hY₀ : 0<log y := zero_lt_one.trans_le hly
  have hL₀ : 0<L := zero_lt_one.trans_le hL₁
  have hF : 0≤F := by unfold F friableCountReal; positivity
  have ha₀ : (1/2:ℝ)≤a := (hS x hx₁ hx₂).1
  have ha : a≤1 := (hS x hx₁ hx₂).2.trans hb.le
  have hQ₁ : 1≤Q := le_add_of_nonneg_right (mul_nonneg (abs_nonneg δ) hx₀.le)
  have hQ₀ : 0<Q := zero_lt_one.trans_le hQ₁
  have hU : 0<U := div_pos hY₀ hX
  have hLX : log x≤L := log_le_log hx₀ hx₂
  have hLog : 1/L≤U := by
    calc
      _ ≤ 1/log x := div_le_div_of_nonneg_left zero_le_one hX hLX
      _ ≤ _ := div_le_div_of_nonneg_right hly hX.le
  have hVlo : log x*log y/4≤V := by
    unfold V
    rw [smoothPerronRealVariance_eq_friableSaddleVariance]
    exact (hV x hx₁ hx₂).1
  have hV₀ : 0<V := (show 0<log x*log y/4 by positivity).trans_le hVlo
  have hVU : log y/V≤4*U := by
    calc
      _ ≤ log y/(log x*log y/4) := div_le_div_of_nonneg_left hY₀.le (by positivity) hVlo
      _ = 4/log x := by field_simp
      _ ≤ _ := by unfold U; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hyL (show 0≤(4:ℝ) by norm_num)) hX.le
  have hQsq : Q^2≤L^(2*D) := by
    rw [Nat.mul_comm 2,pow_mul]
    exact pow_le_pow_left₀ hQ₀.le hQ 2
  have hQpow : Q/L^(2*D)≤Q^(ε-a) := by
    calc
      _ ≤ Q/(Q^2) := div_le_div_of_nonneg_left hQ₀.le (pow_pos hQ₀ _) hQsq
      _ = Q^(-(1:ℝ)) := by rw [rpow_neg_one]; field_simp
      _ ≤ _ := rpow_le_rpow_of_exponent_le hQ₁ (by linarith)
  have hNormWave : ‖smoothCircleWave ⌊x⌋₊ y δ-W‖≤B*F*Q^(ε-a)*U := by
    refine (hW x δ hx₁ hx₂).trans ?_
    change B*Q*F/L^A≤_
    have he : B*Q*F/L^A=B*F*(Q/L^(2*D))*(1/L) := by
      unfold A
      rw [pow_succ]
      ring
    rw [he]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hQpow (by positivity)) hLog (by positivity) (by positivity)
  have hNormWeighted : ‖W-Φ*E‖≤8*K*F*Q^(ε-a)*U := by
    have h := hG x y δ hx hy hly ha₀ ha
    rw [abs_mul,abs_of_pos hx₀] at h
    refine h.trans ?_
    change K*friableSaddleMainModel x y*Q^(ε-a)*(log y/V)≤_
    have hMS := (hΨ x hx₁ hx₂).2
    calc
      _ ≤ (K*(2*F)*Q^(ε-a))*(4*U) := mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMS hK.le) (rpow_nonneg hQ₀.le _))
        hVU (by positivity) (by positivity)
      _ = _ := by ring
  have hPhiB : ‖Φ‖≤J*Q^(ε-a) := by
    have he := (hΦ (δ*x) (a:ℂ) (by simpa only [Complex.ofReal_re]) (by simpa only [Complex.ofReal_re]) (by simp)).1
    rw [Complex.ofReal_re,abs_mul,abs_of_pos hx₀] at he
    exact he
  have hCount : ‖E-(F:ℂ)‖≤P*F*U := by
    have h := hE x x hx₁ le_rfl hx₂
    dsimp only at h
    rw [div_self hx₀.ne',one_rpow,mul_one] at h
    refine h.trans ?_
    change P*F/L^A≤_
    have hA' : 1≤A := by unfold A; omega
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      ((inv_anti₀ hL₀ (by simpa only [pow_one] using pow_le_pow_right₀ hL₁ hA')).trans
        (by simpa only [one_div] using hLog)) (by positivity)
  have hCountW : ‖Φ*(E-(F:ℂ))‖≤J*P*F*Q^(ε-a)*U := by
    rw [norm_mul]
    exact (mul_le_mul hPhiB hCount (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have he : smoothCircleWave ⌊x⌋₊ y δ-(F:ℂ)*smoothArchWave a (δ*x)=
    (smoothCircleWave ⌊x⌋₊ y δ-W)+(W-Φ*E)+Φ*(E-(F:ℂ)) := by
    unfold Φ
    rw [smoothMellinWave_ofReal]
    ring
  change ‖smoothCircleWave ⌊x⌋₊ y δ-(F:ℂ)*smoothArchWave a (δ*x)‖≤C*F*Q^(ε-a)*U
  rw [he]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add hNormWave hNormWeighted))
      hCountW).trans_eq (by unfold C; ring))

end
end Patience.Sharp
