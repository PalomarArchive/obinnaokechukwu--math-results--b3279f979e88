module
public import Patience.ButsonMinorMomentDS29Contour
public import Patience.ButsonMajorHeightSource
public import Patience.ButsonMajorSourceEstimate

/-! The completed integrated major arcs and the degree-one
29/10 moment consume exactly the same H=2001 contour. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter Set
open scoped Topology
noncomputable section

/-- The normalized actual major wave approximation for completed
A=2000 arcs, using the same source contour as the moment. -/
theorem smoothMajorWaveApprox_2000_of_moment_contour {κ : ℕ} (hκ : 45000≤κ)
    {K : ℝ} (hK : 0≤K) (hContour : SmoothMomentNonprincipalContour κ K) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      SmoothMajorWaveApprox X (saddleCutoff 2000 X)
        (smoothSaddle X (saddleCutoff κ X)) (saddleCutoff κ X)
        (threeSmoothErrorScale κ X) C ((1:ℝ)/100) := by
  obtain ⟨C,hC,hWave⟩ := smoothCircleWave_major_polylog_of_character_contour
    (H:=2001) (show 4*(4*2001+2)≤κ by omega)
    (show (0:ℝ)<1/100 by norm_num) (show (1:ℝ)/100<1/2 by norm_num) hK
  obtain ⟨b,hb,hWin⟩ := smoothSaddle_polylog_window (show 8≤κ by omega)
    (show (0:ℝ)<1/2 by norm_num)
  have hα : ∀ᶠ X : ℕ in atTop, smoothSaddle X (saddleCutoff κ X)≤1 := by
    filter_upwards [hWin,eventually_ge_atTop (1:ℕ)] with X hWin hX
    have hX1 : (1:ℝ)≤X := by exact_mod_cast hX
    have hR : (X:ℝ)^((1:ℝ)/2)≤X :=
      (rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (rpow_one _)
    exact (hWin X hR le_rfl).2.trans hb.le
  refine ⟨C,hC, smoothMajorWaveApprox_polylog_of_source_bound
    (κ:=κ) (A:=2000) hC.le (fun X => smoothSaddle X (saddleCutoff κ X))
    (1/100) hα ?_⟩
  filter_upwards [hWave,hContour,eventually_ge_atTop (1:ℕ)]
    with X hWave hContour hX q a _ ha δ _ hBound
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let Q := smoothMajorHeight X q δ
  let w := smoothCircleWave X y ((a:ℝ)/q+δ)
  let M := smoothMajorModel q α y (δ*X) (a:ZMod q)
  let F := friableCountReal X y
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne _)
  have hQ : (q:ℝ)*(1+|δ| *(X:ℝ))=Q := by
    unfold Q smoothMajorHeight
    rw [show |δ*(X:ℝ)|=|δ| *(X:ℝ) from
      (abs_mul δ (X:ℝ)).trans (congrArg (fun z : ℝ => |δ| * z)
        (abs_of_nonneg (Nat.cast_nonneg X)))]
  have hUpper : (q:ℝ)*(1+|δ| *(X:ℝ))≤(log (X:ℝ))^2001 := by
    rw [hQ]
    exact hBound
  have h := hWave (by simpa only [SmoothMomentNonprincipalContour,Nat.reduceMul,Nat.reduceAdd]
    using hContour) q a δ hq ha hUpper
  rw [hQ] at h
  change ‖w-(F:ℂ)*M‖≤C*F*Q^((1:ℝ)/100-α)*threeSmoothErrorScale κ X at h
  have hF : 0<F := by
    unfold F friableCountReal
    rw [Nat.floor_natCast]
    exact_mod_cast friable_count_pos (show 0<X from hX) y
  have hF' : (F:ℂ)≠0 := by exact_mod_cast hF.ne'
  have hw : smoothMajorNormalizedWave X y ((a:ℝ)/q+δ)=w/(F:ℂ) := by
    unfold smoothMajorNormalizedWave w F friableCountReal
    rw [Nat.floor_natCast]
    norm_cast
  change ‖smoothMajorNormalizedWave X y ((a:ℝ)/q+δ)-M‖≤_
  rw [hw,show w/(F:ℂ)-M=(w-(F:ℂ)*M)/(F:ℂ) by field_simp,
    norm_div,Complex.norm_real,Real.norm_of_nonneg hF.le]
  apply (div_le_iff₀ hF).2
  exact h.trans_eq (by change _=C*threeSmoothErrorScale κ X*Q^((1:ℝ)/100-α)*F; ring)

/-- Integrated source Lemma 8.5, at the same completed arc cutoff
and from the identical nonprincipal contour premise. -/
theorem smoothSourceMajorEstimate_2000_of_moment_contour {κ : ℕ} (hκ : 45000≤κ)
    {K : ℝ} (hK : 0≤K) (hContour : SmoothMomentNonprincipalContour κ K) :
    ∃ C : ℝ, 0<C ∧ SmoothSourceMajorEstimate κ 2000 C := by
  obtain ⟨C,hC,hWave⟩ := smoothMajorWaveApprox_2000_of_moment_contour hκ hK hContour
  have hk : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hk
  have hkR : (45000:ℝ)≤κ := by exact_mod_cast hκ
  have hb : (99:ℝ)/100<1-1/(κ:ℝ) := by
    have h := (div_lt_iff₀ hk0).2 (show (1:ℝ)<(1/100)*κ by linarith)
    linarith
  exact smoothSourceMajorEstimate_of_wave (A:=2000) (b:=99/100) (ε:=1/100)
    hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb (by norm_num) hC.le hWave

/-- The A=2000 actual minor pointwise estimate already holds
unconditionally in the fixed-log regime. -/
theorem smoothSourceMinorPointEstimate_2000_actual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ SmoothSourceMinorPointEstimate κ 2000 C ((7:ℝ)/400) := by
  obtain ⟨C,hC,hMinor⟩ := smoothCircleWave_minor_fixed_polylog_saving hκ
  refine ⟨C,hC,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := tendsto_log_atTop.comp ht
  have hLogsmall := (isLittleO_log_rpow_rpow_atTop (2000:ℝ)
    (by norm_num : (0:ℝ)<1)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [hMinor,ht.eventually hLogsmall,hl.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with X hMinor hZsmall hL hX
  dsimp only
  intro θ hθ
  have hL0 : 0≤log (X:ℝ) := zero_le_one.trans hL
  have hX0 : (0:ℝ)≤X := by positivity
  have hQ : saddleCutoff 2000 X≤X := by
    unfold saddleCutoff
    change ‖(log (X:ℝ))^(2000:ℝ)‖≤1*‖(X:ℝ)^(1:ℝ)‖ at hZsmall
    rwa [show (2000:ℝ)=((2000:ℕ):ℝ) by norm_num,rpow_natCast,rpow_one,
      norm_of_nonneg (pow_nonneg hL0 2000),norm_of_nonneg hX0,one_mul] at hZsmall
  simpa only [neg_div] using hMinor (saddleCutoff 2000 X) θ
    (pow_le_pow_right₀ hL (show 32≤2000 by norm_num)) hQ hθ

/-- All three genuine wave estimates at the same cutoff imply
ternary friability, leaving precisely the same actual nonprincipal
contour input. No finite experiment or loop replaces that input. -/
theorem ternaryFriable_of_moment_nonprincipal_contour {κ : ℕ} (hκ : 45000≤κ)
    {K : ℝ} (hK : 0≤K) (hContour : SmoothMomentNonprincipalContour κ K) : TernaryFriable := by
  obtain ⟨Cmajor,_,hM⟩ := smoothSourceMajorEstimate_2000_of_moment_contour hκ hK hContour
  obtain ⟨Cminor,hCminor,hP⟩ := smoothSourceMinorPointEstimate_2000_actual (show 256≤κ by omega)
  obtain ⟨Cmoment,_,hO⟩ := smoothSourceMomentEstimate_29_of_nonprincipal_contour hκ hK hContour
  exact ternaryFriable_of_published_arc_estimates (show 3<κ by omega)
    (show 0<(2000:ℕ) by norm_num) hCminor.le (by norm_num) hM hP hO

/-- The manuscript's true short-order input, with the same
sole genuine nonprincipal contour premise. -/
theorem shortOrders_of_moment_nonprincipal_contour {κ : ℕ} (hκ : 45000≤κ)
    {K : ℝ} (hK : 0≤K) (hContour : SmoothMomentNonprincipalContour κ K) : ShortOrders :=
  short_orders_of_ternary (ternaryFriable_of_moment_nonprincipal_contour hκ hK hContour)

end
end Patience.Sharp
