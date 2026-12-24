module
public import Patience.ButsonMajorPerronScaleContour
public import Patience.ButsonMajorPerronCommonContour

/-! # Unconditional actual small-divisor friable count scaling -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- Literal quantitative small-cutoff scaling in the source's
fixed-polylog window. The same y and anchor saddle are used for
both actual counts. The relative error is at most C/u. -/
theorem friableCountReal_polylog_small_scale {κ : ℕ} (hκ : 8≤κ) {d B : ℝ}
    (hd : 0<d) (hd₁ : d≤1) (hB : 0<B) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ x t : ℝ, (N:ℝ)^d≤t → t≤x → x≤N →
        let y := saddleCutoff κ N
        let a := smoothSaddle x y
        |log (t/x)|≤B*log y →
          |friableCountReal t y-(t/x)^a*friableCountReal x y|≤
            C*(t/x)^a*friableCountReal x y*(log y/log x) := by
  obtain ⟨K,hK,hS⟩ := smoothPerronContour_small_scale_at_anchor
    (by norm_num : (0:ℝ)<1/2) hB
  obtain ⟨P,hP,hE⟩ := smoothPerronContour_polylog_common (A:=1)
    (by omega : 4*(1+1)≤κ) hκ hd hd₁
  obtain ⟨b,_,hA⟩ := smoothSaddle_polylog_window hκ hd
  obtain ⟨M,_,hV⟩ := friableSaddleVariance_polylog_range (by omega : 2≤κ) hd
  let C := 8*K+2*P
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have hL : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto (saddleCutoff κ) atTop atTop := by
    have hk : (0:ℝ)<κ := by exact_mod_cast (show 0<κ by omega)
    unfold saddleCutoff
    simpa only [Function.comp_def,rpow_natCast] using (tendsto_rpow_atTop hk).comp hL
  filter_upwards [hE,hA,hV,hY.eventually_ge_atTop 2,
    (tendsto_log_atTop.comp hY).eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ),friableCountReal_polylog_comparable hκ hd hd₁]
    with N hE hA hV hy hly hN hΨ x t ht₁ htx hx₂
  let y := saddleCutoff κ N
  let a := smoothSaddle x y
  let V := smoothPerronRealVariance y a
  let H := (log y)⁻¹
  let Θ := friableCountReal x y
  let r := t/x
  let U := log y/log x
  let L := log (N:ℝ)
  change |log r|≤B*log y → |friableCountReal t y-r^a*Θ|≤C*r^a*Θ*U
  intro hrL
  have ht : 1<t := (one_lt_rpow (by exact_mod_cast (show 1<N by omega)) hd).trans_le ht₁
  have hx := ht.trans_le htx
  have hx₀ := zero_lt_one.trans hx
  have hr : 0<r := div_pos (zero_lt_one.trans ht) hx₀
  have hΘ : 0≤Θ := by unfold Θ friableCountReal; positivity
  have hX : 0<log x := log_pos hx
  have hly' : 1≤log y := hly
  have hY₀ : 0<log y := zero_lt_one.trans_le hly'
  have hU : 0<U := div_pos hY₀ hX
  have hL₀ : 0<L := hX.trans_le (log_le_log hx₀ hx₂)
  have hLog : 1/L≤U := by
    calc
      _ ≤ 1/log x := div_le_div_of_nonneg_left zero_le_one hX (log_le_log hx₀ hx₂)
      _ ≤ _ := div_le_div_of_nonneg_right hly' hX.le
  have ha₀ : (1/2:ℝ)≤a := (hA x (ht₁.trans htx) hx₂).1
  have hVlo : log x*log y/4≤V := by
    unfold V
    rw [smoothPerronRealVariance_eq_friableSaddleVariance]
    exact (hV x (ht₁.trans htx) hx₂).1
  have hV₀ : 0<V := (show 0<log x*log y/4 by positivity).trans_le hVlo
  have hVU : (log y)^2/V≤4*U := by
    calc
      _ ≤ (log y)^2/(log x*log y/4) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hVlo
      _ = _ := by unfold U; field_simp
  let X := smoothPerronContour x y a H
  let Y := smoothPerronContour t y a H
  let Z : ℂ := (r^a:ℝ)
  have hScaling : ‖Y-Z*X‖≤8*K*r^a*Θ*U := by
    have h := hS x y r hx hy hly' ha₀ hr hrL
    have he : r*x=t := by unfold r; exact div_mul_cancel₀ _ hx₀.ne'
    rw [he] at h
    refine h.trans ?_
    change K*r^a*friableSaddleMainModel x y*((log y)^2/V)≤_
    have hM := (hΨ x (ht₁.trans htx) hx₂).2
    calc
      _ ≤ (K*r^a*(2*Θ))*(4*U) := mul_le_mul
        (mul_le_mul_of_nonneg_left hM (by positivity)) hVU (by positivity) (by positivity)
      _ = _ := by ring
  have hEY : ‖Y-(friableCountReal t y:ℂ)‖≤P*r^a*Θ*U := by
    refine (hE x t ht₁ htx hx₂).trans ?_
    change P*r^a*Θ/L^1≤_
    rw [pow_one,div_eq_mul_inv,← one_div]
    exact mul_le_mul_of_nonneg_left hLog (by positivity)
  have hEX : ‖X-(Θ:ℂ)‖≤P*Θ*U := by
    have he := hE x x (ht₁.trans htx) le_rfl hx₂
    dsimp only at he
    rw [div_self hx₀.ne',one_rpow,mul_one,pow_one] at he
    refine he.trans ?_
    change P*Θ/L≤_
    rw [div_eq_mul_inv,← one_div]
    exact mul_le_mul_of_nonneg_left hLog (by positivity)
  have hEX' : ‖Z*(X-(Θ:ℂ))‖≤P*r^a*Θ*U := by
    rw [norm_mul,show ‖Z‖=r^a by
      unfold Z; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hr _)]]
    exact (mul_le_mul_of_nonneg_left hEX (rpow_nonneg hr.le _)).trans_eq (by ring)
  have hId : ((friableCountReal t y:ℂ)-((r^a:ℝ):ℂ)*(Θ:ℂ)) =
      ((friableCountReal t y:ℂ)-Y)+(Y-Z*X)+Z*(X-(Θ:ℂ)) := by unfold Z; ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,hId]
  have hEY' : ‖(friableCountReal t y:ℂ)-Y‖≤P*r^a*Θ*U := by rwa [norm_sub_rev]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add hEY' hScaling)) hEX').trans_eq
      (by unfold C; ring))

end
end Patience.Sharp
