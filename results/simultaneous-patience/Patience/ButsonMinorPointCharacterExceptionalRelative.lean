module
public import Patience.ButsonMinorPointCharacterExceptionalContour

/-! # Fixed-polylogarithmic relative exceptional contour bound

The genuine HT count scale absorbs the numerical contour terms.
The only exceptional arithmetic premise remains the signed explicit
formula upper bound on the actual von Mangoldt sum.
-/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- The actual Perron numerator, uniformly at comparable real arguments,
is bounded by Ψ times one global logarithm. -/
theorem smoothPerronNumerator_polylog_le_count {κ : ℕ} (hκ : 8≤κ) {δ : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let y := saddleCutoff κ N
      ∀ x : ℝ, (N:ℝ)^δ≤x → x≤N →
        let a := smoothSaddle x y
        x^a*friableRealZeta y a≤C*friableCountReal x y*log (N:ℝ) := by
  obtain ⟨b,hb,hWin⟩ := smoothSaddle_polylog_window hκ hδ
  obtain ⟨D,hD,hVar⟩ := friableSaddleVariance_polylog_range (by omega : 2≤κ) hδ
  let W := √(2*π*D)
  have hW : 0<W := by unfold W; positivity
  refine ⟨2*W,by positivity,?_⟩
  let L (N : ℕ) := log (N:ℝ)
  let Y (N : ℕ) := saddleCutoff κ N
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto Y atTop atTop := by
    unfold Y saddleCutoff
    exact (tendsto_pow_atTop (by omega : κ≠0)).comp hL
  have hLogY : ∀ᶠ N : ℕ in atTop, log (Y N)≤L N := by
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
  filter_upwards [hWin,hVar,friableCountReal_polylog_comparable hκ hδ hδ₁,hLogY,
    hY.eventually_ge_atTop (2:ℝ),hL.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)]
    with N hWin hVar hCount hlY hy hL₁ hN
  dsimp only
  intro x hxL hxU
  let y := Y N
  let l := L N
  let a := smoothSaddle x y
  have hl : 0<l := zero_lt_one.trans_le hL₁
  have hx : 1<x := (one_lt_rpow (show (1:ℝ)<N by exact_mod_cast (show 1<N by omega)) hδ).trans_le hxL
  obtain ⟨ha₁,hab⟩ := hWin x hxL hxU
  have ha : 0<a := by linarith
  have haU : a≤1 := hab.trans hb.le
  have hV₀ := friableSaddleVariance_pos hy ha
  have hVB : friableSaddleVariance y a≤D*l^2 := by
    have h := (hVar x hxL hxU).2
    have hxlog : log x≤l := log_le_log (zero_lt_one.trans hx) hxU
    refine h.trans ?_
    calc
      _ ≤ D*l*l := mul_le_mul
        (mul_le_mul_of_nonneg_left hxlog hD.le) hlY (log_nonneg (by linarith)) (by positivity)
      _ = _ := by ring
  have hDen : a*√(2*π*friableSaddleVariance y a)≤W*l := by
    calc
      _ ≤ √(2*π*friableSaddleVariance y a) :=
        mul_le_of_le_one_left (sqrt_nonneg _) haU
      _ ≤ √(2*π*(D*l^2)) := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVB (by positivity))
      _ = _ := by
        rw [show 2*π*(D*l^2)=(2*π*D)*l^2 by ring,sqrt_mul (by positivity),sqrt_sq hl.le]
  have hc := (hCount x hxL hxU).2
  change x^a*friableRealZeta y a/(a*√(2*π*friableSaddleVariance y a))≤
    2*friableCountReal x y at hc
  have hp := (div_le_iff₀ (show 0<a*√(2*π*friableSaddleVariance y a) by positivity)).mp hc
  have hF : 0≤friableCountReal x y := by unfold friableCountReal; positivity
  exact (hp.trans (mul_le_mul_of_nonneg_left hDen (by positivity : 0≤2*friableCountReal x y))).trans_eq (by ring)

/-- The actual exceptional contour scale compatible with the entire
major-wave consumer, conditional only on the signed Mangoldt bound. -/
theorem smoothCharacterContour_exceptional_polylog_of_signed_psi {κ H : ℕ}
    (hκ : 4*(4*H+2)+2≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let L := log (N:ℝ)
      let y := saddleCutoff κ N
      let T := L^(2*(4*H+2))
      ∀ x : ℝ, (N:ℝ)^((1:ℝ)/2)≤x → x≤N →
        ∀ (m : ℕ), 0<m → (m:ℝ)≤L^H →
        ∀ χ : DirichletCharacter ℂ m, χ^2=1 →
        smoothCharacterPsi χ y≤(log 2/16)*y →
          ‖smoothCharacterContour x y (smoothSaddle x y) T χ‖≤
            C*friableCountReal x y/L^(4*H+1) := by
  have hκ₈ : 8≤κ := by omega
  obtain ⟨b,hb,hWin⟩ := smoothSaddle_polylog_window hκ₈ (show (0:ℝ)<1/2 by norm_num)
  obtain ⟨D,hD,hNum⟩ := smoothPerronNumerator_polylog_le_count hκ₈
    (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  refine ⟨D*2/π,by positivity,?_⟩
  let L (N : ℕ) := log (N:ℝ)
  let Y (N : ℕ) := saddleCutoff κ N
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto Y atTop atTop := by
    unfold Y saddleCutoff
    exact (tendsto_pow_atTop (by omega : κ≠0)).comp hL
  filter_upwards [hWin,hNum,hY.eventually (smoothCharacterContour_exceptional_of_signed_psi hb
    (show (0:ℝ)≤(H:ℝ) by positivity) (show (0:ℝ)≤2 by norm_num)),
    hL.eventually_ge_atTop 2,eventually_ge_atTop (2:ℕ)] with N hWin hNum hE hL₁ hN
  dsimp only
  intro x hxL hxU m hm hmq χ hχ hψ
  let y := Y N
  let l := L N
  let a := smoothSaddle x y
  let T := l^(2*(4*H+2))
  have hl : 0<l := by linarith
  have hl₁ : 1≤l := by linarith
  have hy : 0<y := pow_pos hl _
  have hx : 0<x := (rpow_pos_of_pos (show (0:ℝ)<N by exact_mod_cast (show 0<N by omega)) _).trans_le hxL
  obtain ⟨ha₁,hab⟩ := hWin x hxL hxU
  have ha : 0<a := by linarith
  have hT : 0<T := pow_pos hl _
  have hTy : 2*T≤√y := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ = 4*l^(4*(4*H+2)) := by unfold T; rw [mul_pow,← pow_mul]; ring
      _ ≤ l^2*l^(4*(4*H+2)) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = l^(4*(4*H+2)+2) := by rw [pow_add]; ring
      _ ≤ y := pow_le_pow_right₀ hl₁ hκ
  have hmy : (m:ℝ)≤y^(H:ℝ) := by
    rw [rpow_natCast]
    refine hmq.trans (pow_le_pow_left₀ hl.le ?_ H)
    exact le_self_pow₀ hl₁ (by omega)
  have h := hE x a T m χ hx ha hab hT.le hTy hm hmy hχ hψ
  have hRate : y^(-(2:ℝ))*T*l≤(l^(4*H+1))⁻¹ := by
    have hPow : l^(2*(4*H+2)+1+(4*H+1))≤l^(κ*2) :=
      pow_le_pow_right₀ hl₁ (by omega)
    have hp : T*l*l^(4*H+1)≤y^2 := by
      calc
        _ = l^(2*(4*H+2)+1)*l^(4*H+1) := by
          unfold T
          rw [pow_succ l (2*(4*H+2))]
        _ = l^(2*(4*H+2)+1+(4*H+1)) := (pow_add _ _ _).symm
        _ ≤ l^(κ*2) := hPow
        _ = _ := by rw [pow_mul]; rfl
    rw [rpow_neg hy.le,rpow_two]
    rw [← one_div (l^(4*H+1))]
    apply (le_div_iff₀ (pow_pos hl _)).mpr
    have HH := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr (sq_nonneg y))
    rw [inv_mul_cancel₀ (pow_ne_zero _ hy.ne')] at HH
    simpa only [mul_assoc] using HH
  have hDen : (π*a)⁻¹≤2/π := by
    rw [show (2:ℝ)/π=(π*(1/2))⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ha₁ pi_pos.le)
  refine h.trans ?_
  let S := friableCountReal x y
  change x^a*friableRealZeta y a*(y^(-(2:ℝ))*T/(π*a)) ≤ (D*2/π)*S/l^(4*H+1)
  calc
    _ ≤ (D*S*l)*(y^(-(2:ℝ))*T/(π*a)) :=
      mul_le_mul_of_nonneg_right (hNum x hxL hxU) (by positivity)
    _ = D*S*(y^(-(2:ℝ))*T*l)*(π*a)⁻¹ := by ring
    _ ≤ D*S*(l^(4*H+1))⁻¹*(2/π) := mul_le_mul
      (mul_le_mul_of_nonneg_left hRate (by unfold S friableCountReal; positivity)) hDen
      (inv_nonneg.mpr (by positivity)) (by unfold S friableCountReal; positivity)
    _ = _ := by ring

end
end Patience.Sharp
