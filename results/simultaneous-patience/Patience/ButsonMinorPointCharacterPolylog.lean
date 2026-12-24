module
public import Patience.ButsonMinorPointCharacterTruncation
public import Patience.ButsonMajorPerronPolylogCount

/-! # Unconditional relative character Perron truncation at the true cutoff
The character integral itself is not assumed small. The theorem controls
the approximation error uniformly at every comparable real endpoint.
-/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- On the actual fixed-polylog cutoff, the genuine truncated character
Perron integral approximates the rational character count to any allowed
logarithmic precision, uniformly in the character and in local x. -/
theorem smoothCharacterContour_polylog_count_error {κ A : ℕ} (hκ : 8≤κ)
    (hHeight : 4*(A+1)≤κ) {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      let T := (log (N:ℝ))^(2*(A+1))
      ∀ x : ℝ, (N:ℝ)^δ≤x → x≤N →
      ∀ (m : ℕ) (χ : DirichletCharacter ℂ m),
        ‖smoothCharacterContour x y (smoothSaddle x y) T χ -
          smoothMajorTwistedFriable x y 0 m χ‖ ≤
          C*friableCountReal x y/(log (N:ℝ))^A := by
  obtain ⟨b,hb,hbnds⟩ := smoothSaddle_polylog_window hκ hδ
  obtain ⟨D,hD,hV⟩ := friableSaddleVariance_polylog_range (by omega : 2≤κ) hδ
  let K := 2*(1+exp (2:ℝ)*((2+2*√π)/√(2*π)+1))
  let W := √(2*π*D)
  have hW : 0<W := by unfold W; positivity
  have hK : 0<K := by unfold K; positivity
  refine ⟨2*K*W,by positivity,?_⟩
  let L (N : ℕ) := log (N:ℝ)
  let Y (N : ℕ) := saddleCutoff κ N
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto Y atTop atTop := by
    unfold Y saddleCutoff
    exact (tendsto_pow_atTop (by omega : κ≠0)).comp hL
  have hLogRatio : ∀ᶠ N : ℕ in atTop, log (Y N)≤L N := by
    have hh := isLittleO_log_id_atTop.bound
      (c:=(κ:ℝ)⁻¹) (inv_pos.mpr (by exact_mod_cast (show 0<κ by omega)))
    filter_upwards [hL.eventually hh,hL.eventually_ge_atTop 1] with N H hl
    change ‖log (L N)‖ ≤ (κ:ℝ)⁻¹*‖L N‖ at H
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hl),
      abs_of_nonneg (zero_le_one.trans hl)] at H
    unfold Y saddleCutoff
    change log ((L N)^κ)≤L N
    rw [log_pow]
    calc
      _ ≤ (κ:ℝ)*((κ:ℝ)⁻¹*L N) := mul_le_mul_of_nonneg_left H (by positivity)
      _ = _ := by field_simp
  filter_upwards [hbnds,hV,friableCountReal_polylog_comparable hκ hδ hδ₁,
    hY.eventually (smoothPerronEuler_restricted_long hb 1),hLogRatio,
    hY.eventually_ge_atTop (exp 1),hY.eventually_ge_atTop (2:ℝ),
    hL.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)]
    with N hwin hvar hcount hd hlog hyE hy hL₁ hN
  dsimp only
  intro x hxL hxU m χ
  let y := Y N
  let l := L N
  let a := smoothSaddle x y
  let T := l^(2*(A+1))
  have hl : 0<l := zero_lt_one.trans_le hL₁
  have hy₀ : 0<y := by linarith
  have hylog : 1≤log y := by
    have h := log_le_log (exp_pos 1) hyE
    simpa only [log_exp] using h
  have hx₁ : 1<x := (one_lt_rpow (show (1:ℝ)<(N:ℝ) by exact_mod_cast (show 1<N by omega)) hδ).trans_le hxL
  have hx : 0<x := zero_lt_one.trans hx₁
  obtain ⟨ha₁,hab⟩ := hwin x hxL hxU
  have ha : 0<a := by linarith
  have haU : a≤1 := hab.trans hb.le
  have hT : 1≤T := one_le_pow₀ hL₁
  have hT₀ : 0<T := zero_lt_one.trans_le hT
  have hYY : T^2≤y := by
    change (l^(2*(A+1)))^2≤l^κ
    rw [← pow_mul]
    exact pow_le_pow_right₀ hL₁ (by omega : 2*(A+1)*2≤κ)
  have hTy : T≤√y := Real.le_sqrt_of_sq_le hYY
  have hηT : y⁻¹≤(√T)⁻¹ := by
    apply inv_anti₀ (sqrt_pos.mpr hT₀)
    exact (sqrt_le_self_iff.mpr (Or.inr hT)).trans ((le_self_pow₀ hT (by decide : 2≠0)).trans hYY)
  have hDamp (t : ℝ) (ht : 1≤|t|) (ht' : |t|≤T) :
      ‖smoothPerronEuler y (smoothPerronLine a t)‖ ≤ y⁻¹*friableRealZeta y a := by
    have h := hd a t ha hab (((inv_le_one₀ (by linarith : 0<log y)).mpr hylog).trans ht)
      (ht'.trans hTy)
    simpa only [smoothPerronLine,rpow_neg_one,mul_comm] using h
  have hErr := smoothCharacterContour_count_error_gaussian hx ha haU hT
    (inv_nonneg.mpr hy₀.le) hηT hDamp χ
  have hV₀ := friableSaddleVariance_pos hy ha
  have hVB : friableSaddleVariance y a≤D*l^2 := by
    have h := (hvar x hxL hxU).2
    have hxlog : log x≤l := log_le_log hx hxU
    refine h.trans ?_
    calc
      _ ≤ D*l*l := mul_le_mul
        (mul_le_mul_of_nonneg_left hxlog hD.le) hlog (log_nonneg (by linarith)) (by positivity)
      _ = _ := by ring
  have hDen : a*√(2*π*friableSaddleVariance y a)≤ W*l := by
    calc
      _ ≤ √(2*π*friableSaddleVariance y a) :=
        mul_le_of_le_one_left (sqrt_nonneg _) haU
      _ ≤ √(2*π*(D*l^2)) := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVB (by positivity))
      _ = _ := by
        rw [show 2*π*(D*l^2)=(2*π*D)*l^2 by ring,sqrt_mul (by positivity),sqrt_sq hl.le]
  have hmain := (hcount x hxL hxU).2
  have hNat : x^a*friableRealZeta y a≤(2*friableCountReal x y)*(W*l) := by
    have hpos : 0<a*√(2*π*friableSaddleVariance y a) := by positivity
    change x^a*friableRealZeta y a/(a*√(2*π*friableSaddleVariance y a))≤
      2*friableCountReal x y at hmain
    have hp := (div_le_iff₀ hpos).mp hmain
    refine hp.trans (mul_le_mul_of_nonneg_left hDen ?_)
    unfold friableCountReal
    positivity
  have hTroot : √T=l^(A+1) := by
    rw [show T=(l^(A+1))^2 by unfold T; rw [← pow_mul,mul_comm 2],sqrt_sq (by positivity)]
  refine hErr.trans ?_
  change K*(x^a*friableRealZeta y a)/√T ≤ (2*K*W)*friableCountReal x y/l^A
  calc
    _ ≤ K*((2*friableCountReal x y)*(W*l))/√T := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNat hK.le) (sqrt_nonneg _)
    _ = _ := by rw [hTroot,pow_succ]; field_simp

end
end Patience.Sharp
