module
public import Patience.ButsonMajorPerronOriginAsymptotic
public import Patience.ButsonMajorPerronSmallScale
public import Patience.ButsonMajorPerronSaddleShiftRate

/-! # Actual scaled slow-phase waves in the principal Möbius sum -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- Every actual divisor-scale wave in the bounded polylog range
has the same anchor count, saddle, and slow phase coefficient.
Its error retains the genuine divisor factor n^(-α), slow-frequency
decay, and relative 1/u. -/
theorem smoothCircleWave_polylog_scaled_asymptotic {κ D : ℕ}
    (hκ : 4*(2*D+2)≤κ) (hκ₈ : 8≤κ) {d ε : ℝ}
    (hd : 0<d) (hd₁ : d≤1) (hε : 0<ε) (hε₁ : ε<1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (x δ : ℝ) (n : ℕ), (N:ℝ)^d≤x → x≤N → 0<n → (n:ℝ)≤(log (N:ℝ))^D →
        1+|δ| * x≤(log (N:ℝ))^D →
        let y := saddleCutoff κ N
        let a := smoothSaddle x y
        ‖smoothCircleWave ⌊x/(n:ℝ)⌋₊ y ((n:ℝ)*δ)-
          (((n:ℝ)^(-a)*friableCountReal x y:ℝ):ℂ)*smoothArchWave a (δ*x)‖ ≤
          C*(n:ℝ)^(-a)*friableCountReal x y*(1+|δ| * x)^(ε-a)*(log y/log x) := by
  have hd₂ : 0<d/2 := by positivity
  have hd₂₁ : d/2≤1 := by linarith
  let D₀ : ℝ := (D:ℝ)+1
  have hD₀ : 0<D₀ := by unfold D₀; positivity
  obtain ⟨K,hK,hW⟩ := smoothCircleWave_polylog_origin_asymptotic hκ hκ₈ hd₂ hd₂₁ hε hε₁
  obtain ⟨S,hS,hScale⟩ := friableCountReal_polylog_small_scale hκ₈ hd₂ hd₂₁ hD₀
  obtain ⟨J,hJ,hΦ⟩ := smoothMellinWave_oscillatory_two_derivatives hε hε₁
  obtain ⟨B,hB,hΦS⟩ := smoothArchWave_sub_le_shift hε hε₁
  obtain ⟨b,hb,hA⟩ := smoothSaddle_polylog_window hκ₈ hd₂
  obtain ⟨V₀,_,hV⟩ := friableSaddleVariance_polylog_range (by omega : 2≤κ) hd₂
  let C := K*(1+S)*(2/d)+S*J+B*(8*D₀/d)
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have hκ₀ : (0:ℝ)<κ := by exact_mod_cast (show 0<κ by omega)
  have hκ₁ : (1:ℝ)≤κ := by exact_mod_cast (show 1≤κ by omega)
  have hL : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto (saddleCutoff κ) atTop atTop := by
    unfold saddleCutoff
    simpa only [Function.comp_def,rpow_natCast] using (tendsto_rpow_atTop hκ₀).comp hL
  have hLW : ∀ᶠ N : ℕ in atTop, log (saddleCutoff κ N)≤(d/2)*log (N:ℝ) := by
    have h := (isLittleO_log_id_atTop).bound (c:=d/(2*(κ:ℝ))) (by positivity)
    filter_upwards [hL.eventually h,hL.eventually_ge_atTop 1] with N hn hl
    have hl₀ : 0<log (N:ℝ) := zero_lt_one.trans_le hl
    have H : log (log (N:ℝ))≤(d/(2*(κ:ℝ)))*log (N:ℝ) := by
      simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hl),abs_of_pos hl₀] using hn
    unfold saddleCutoff
    rw [log_pow]
    refine (mul_le_mul_of_nonneg_left H hκ₀.le).trans_eq ?_
    field_simp
  have hSmall : ∀ᶠ N : ℕ in atTop, (log (N:ℝ))^D≤(N:ℝ)^(d/2) := by
    have h := (isLittleO_log_rpow_rpow_atTop (D:ℝ) hd₂).bound (c:=1) (by norm_num)
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h,hL.eventually_ge_atTop 1]
      with N hn hl
    rw [Real.rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (zero_le_one.trans hl) _),
      abs_of_nonneg (rpow_nonneg N.cast_nonneg _),one_mul] at hn
    exact hn
  filter_upwards [hW,hScale,hA,hV,hLW,hSmall,hY.eventually_ge_atTop 2,
    (tendsto_log_atTop.comp hY).eventually_ge_atTop 1,
    hL.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)]
    with N hW hScale hA hV hLW hSmall hy hly hL₁ hN x δ n hx₁ hx₂ hn hn₂ hQ
  let y := saddleCutoff κ N
  let a := smoothSaddle x y
  let t := x/(n:ℝ)
  let aₜ := smoothSaddle t y
  let r := (n:ℝ)^(-a)
  let F := friableCountReal x y
  let G := friableCountReal t y
  let Q := 1+|δ| * x
  let ell := δ*x
  let U := log y/log x
  have hN₁ : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN₀ := zero_lt_one.trans hN₁
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hn₀ : (0:ℝ)<n := zero_lt_one.trans_le hn₁
  have hx : 1<x := (one_lt_rpow hN₁ hd).trans_le hx₁
  have hx₀ := zero_lt_one.trans hx
  have ht₀ : 0<t := div_pos hx₀ hn₀
  have htx : t≤x := div_le_self hx₀.le hn₁
  have ht₁ : (N:ℝ)^(d/2)≤t := by
    apply (le_div_iff₀ hn₀).mpr
    calc
      _ ≤ (N:ℝ)^(d/2)*(N:ℝ)^(d/2) :=
        mul_le_mul_of_nonneg_left (hn₂.trans hSmall) (rpow_nonneg hN₀.le _)
      _ = (N:ℝ)^d := by rw [← rpow_add hN₀]; congr 1; ring
      _ ≤ _ := hx₁
  have ht : 1<t := (one_lt_rpow hN₁ hd₂).trans_le ht₁
  have ht₂ : t≤N := htx.trans hx₂
  have hX : 0<log x := log_pos hx
  have hT : 0<log t := log_pos ht
  have hLY : 1≤log y := hly
  have hY₀ : 0<log y := zero_lt_one.trans_le hLY
  have hF : 0≤F := by unfold F friableCountReal; positivity
  have hG : 0≤G := by unfold G friableCountReal; positivity
  have hr : 0<r := rpow_pos_of_pos hn₀ _
  have hU : 0<U := div_pos hY₀ hX
  have hQ₁ : 1≤Q := le_add_of_nonneg_right (mul_nonneg (abs_nonneg δ) hx₀.le)
  have hQ₀ : 0<Q := zero_lt_one.trans_le hQ₁
  have ha₀ := (hA x (ht₁.trans htx) hx₂).1
  have ha : a≤1 := (hA x (ht₁.trans htx) hx₂).2.trans hb.le
  have hta : aₜ≤1 := (hA t ht₁ ht₂).2.trans hb.le
  have haa : a≤aₜ := smoothSaddle_antitone_first ht htx hy
  have hLt : (d/2)*log (N:ℝ)≤log t := by
    have h := log_le_log (rpow_pos_of_pos hN₀ _) ht₁
    rwa [log_rpow hN₀] at h
  have hLx : log x≤log (N:ℝ) := log_le_log hx₀ hx₂
  have hLU : log y≤log x := (hLW.trans hLt).trans (log_le_log ht₀ htx)
  have hu₁ : U≤1 := (div_le_one hX).mpr hLU
  have hUX : log y/log t≤(2/d)*U := by
    have hDt : (d/2)*log x≤log t := (mul_le_mul_of_nonneg_left hLx hd₂.le).trans hLt
    calc
      _ ≤ log y/((d/2)*log x) := div_le_div_of_nonneg_left hY₀.le (by positivity) hDt
      _ = _ := by unfold U; field_simp
  have heR : t/x=(n:ℝ)⁻¹ := by unfold t; field_simp
  have hePow : (t/x)^a=r := by rw [heR,inv_rpow hn₀.le,← rpow_neg hn₀.le]
  have hlogn : log (n:ℝ)≤D₀*log y := by
    have h := log_le_log hn₀ hn₂
    rw [log_pow] at h
    have hLy : log y=(κ:ℝ)*log (log (N:ℝ)) := by unfold y saddleCutoff; rw [log_pow]
    have hLL : 0≤log (log (N:ℝ)) := log_nonneg hL₁
    calc
      _ ≤ (D:ℝ)*log (log (N:ℝ)) := h
      _ ≤ D₀*((κ:ℝ)*log (log (N:ℝ))) := by
        have h1 := mul_le_mul_of_nonneg_right (show (D:ℝ)≤D₀ by unfold D₀; linarith) hLL
        have h2 := mul_le_mul_of_nonneg_right hκ₁ hLL
        calc
          _ ≤ D₀*log (log (N:ℝ)) := h1
          _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [one_mul] using h2) hD₀.le
      _ = _ := by rw [hLy]
  have hRatio : |log (t/x)|≤D₀*log y := by
    rw [heR,log_inv,abs_neg,abs_of_nonneg (log_nonneg hn₁)]
    exact hlogn
  have hCount := hScale x t ht₁ htx hx₂ hRatio
  rw [hePow] at hCount
  have hCount' : G≤(1+S)*r*F := by
    have h₁ : G-r*F≤S*r*F*U := (abs_le.mp hCount).2
    have h₂ := mul_le_of_le_one_right (show 0≤S*r*F by positivity) hu₁
    nlinarith only [h₁,h₂]
  have hSaddleDiff : aₜ-a≤(8*D₀/d)*U := by
    have h := smoothSaddle_sub_le_logRatio ht htx hy
    have hLdiff : log x-log t=log (n:ℝ) := by
      unfold t
      rw [log_div hx₀.ne' hn₀.ne']
      ring
    dsimp only at h
    rw [hLdiff] at h
    have hVar : log t*log y/4≤friableSaddleVariance y aₜ := (hV t ht₁ ht₂).1
    calc
      _ ≤ log (n:ℝ)/friableSaddleVariance y aₜ := h
      _ ≤ D₀*log y/(log t*log y/4) := div_le_div₀ (mul_nonneg hD₀.le hY₀.le) hlogn (by positivity) hVar
      _ = 4*D₀/log t := by field_simp
      _ ≤ 4*D₀*(log y/log t) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hLY (show 0≤4*D₀ by positivity)]) hT.le
      _ ≤ _ := (mul_le_mul_of_nonneg_left hUX (by positivity)).trans_eq (by ring)
  have heδ : ((n:ℝ)*δ)*t=ell := by unfold t ell; field_simp
  have hqe : 1+|(n:ℝ)*δ| * t=Q := by
    rw [abs_mul,abs_of_pos hn₀]
    unfold t Q
    field_simp
  have hqe' : 1+|ell|=Q := by unfold ell Q; rw [abs_mul,abs_of_pos hx₀]
  have hE := hW t ((n:ℝ)*δ) ht₁ ht₂ (by rwa [hqe])
  dsimp only at hE
  rw [heδ,hqe] at hE
  have hFirst : ‖smoothCircleWave ⌊t⌋₊ y ((n:ℝ)*δ)-(G:ℂ)*smoothArchWave aₜ ell‖≤
      (K*(1+S)*(2/d))*r*F*Q^(ε-a)*U := by
    refine hE.trans ?_
    have hp : Q^(ε-aₜ)≤Q^(ε-a) := rpow_le_rpow_of_exponent_le hQ₁ (sub_le_sub_left haa _)
    calc
      _ ≤ (K*((1+S)*r*F)*Q^(ε-a))*((2/d)*U) := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hCount' hK.le) hp (rpow_nonneg hQ₀.le _) (by positivity))
        hUX (by positivity) (by positivity)
      _ = _ := by ring
  have hPhi : ‖smoothArchWave aₜ ell‖≤J*Q^(ε-a) := by
    have h := (hΦ ell (aₜ:ℂ) (by simpa only [Complex.ofReal_re] using ha₀.trans haa)
      (by simpa only [Complex.ofReal_re] using hta) (by simp)).1
    rw [smoothMellinWave_ofReal,Complex.ofReal_re,hqe'] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hQ₁ (sub_le_sub_left haa _)) hJ.le)
  have hSecond : ‖((G:ℂ)-((r*F:ℝ):ℂ))*smoothArchWave aₜ ell‖≤
      (S*J)*r*F*Q^(ε-a)*U := by
    rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul hCount hPhi (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hThird : ‖((r*F:ℝ):ℂ)*(smoothArchWave aₜ ell-smoothArchWave a ell)‖≤
      (B*(8*D₀/d))*r*F*Q^(ε-a)*U := by
    have h := hΦS ell a aₜ ha₀ haa hta
    rw [hqe'] at h
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤r*F)]
    exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hSaddleDiff (by positivity)))
      (by positivity : 0≤r*F)).trans_eq (by ring)
  change ‖smoothCircleWave ⌊t⌋₊ y ((n:ℝ)*δ)-((r*F:ℝ):ℂ)*smoothArchWave a ell‖≤C*r*F*Q^(ε-a)*U
  rw [show smoothCircleWave ⌊t⌋₊ y ((n:ℝ)*δ)-((r*F:ℝ):ℂ)*smoothArchWave a ell =
    (smoothCircleWave ⌊t⌋₊ y ((n:ℝ)*δ)-(G:ℂ)*smoothArchWave aₜ ell)+
    (((G:ℂ)-((r*F:ℝ):ℂ))*smoothArchWave aₜ ell)+
    ((r*F:ℝ):ℂ)*(smoothArchWave aₜ ell-smoothArchWave a ell) by ring]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add hFirst hSecond)) hThird).trans_eq
      (by unfold C; ring))

end
end Patience.Sharp
