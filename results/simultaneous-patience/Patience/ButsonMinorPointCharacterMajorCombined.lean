module
public import Patience.ButsonMinorPointCharacterMajorConsumer
public import Patience.ButsonMajorPrincipalError
public import Patience.ButsonMajorPolylogErrorScale

/-! # Actual fixed-polylogarithmic major wave, with one analytic input

Combines the source-faithful principal asymptotic with the full
nonprincipal contour-to-wave reduction. The only remaining analytic
premise is a quantitative bound on the actual nonprincipal contours.
-/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- Source major-wave asymptotic at the genuine signed height.
The coarse nonprincipal remainder is absorbed at the target
Q^(ε−α) log(y)/log(N) scale. -/
theorem smoothCircleWave_major_polylog_of_character_contour {κ H : ℕ}
    (hκ : 4*(4*H+2)≤κ) {ε K : ℝ} (hε : 0<ε) (hε₁ : ε<1/2) (hK : 0≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let L := log (N:ℝ)
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      let T := L^(2*(4*H+2))
      (∀ (x : ℝ), (N:ℝ)^((1:ℝ)/2)≤x → x≤N →
        ∀ (m : ℕ), 0<m → (m:ℝ)≤L^H →
        ∀ χ : DirichletCharacter ℂ m, χ≠1 →
          ‖smoothCharacterContour x y (smoothSaddle x y) T χ‖ ≤
            K*friableCountReal x y/L^(4*H+1)) →
      ∀ (q a : ℕ) (δ : ℝ), ∀ hq : 0<q, a.Coprime q →
        let Q := (q:ℝ)*(1+|δ| * (N:ℝ))
        Q≤L^H →
        haveI : NeZero q := ⟨hq.ne'⟩
        ‖smoothCircleWave N y ((a:ℝ)/q+δ)-
          (friableCountReal N y:ℂ)*smoothMajorModel q α y (δ*N) (a:ZMod q)‖ ≤
          C*friableCountReal N y*Q^(ε-α)*threeSmoothErrorScale κ N := by
  have hκ₈ : 8≤κ := by omega
  obtain ⟨P,hP,hPr⟩ := smoothMajorSourcePrincipal_polylog_asymptotic (D:=H)
    (by omega) hκ₈ (show (0:ℝ)<1/2 by norm_num) (by norm_num) hε hε₁
  obtain ⟨R,hR,hRem⟩ := smoothMajorWave_polylog_of_character_contour (H:=H) (A:=H+1)
    hκ₈ (by omega) hK
  obtain ⟨b,hb,hA⟩ := smoothSaddle_polylog_window hκ₈ (show (0:ℝ)<1/2 by norm_num)
  refine ⟨R+P,by positivity,?_⟩
  have hL : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto (saddleCutoff κ) atTop atTop :=
    (tendsto_pow_atTop (by omega : κ≠0)).comp hL
  filter_upwards [hPr,hRem,hA,hL.eventually_ge_atTop 1,hY.eventually_ge_atTop (exp 1),
    threeSmoothErrorScale_polylog_eq (by omega : 0<κ),eventually_ge_atTop (2:ℕ)] with N hPr hRem hA hL₁ hY₁ hScaleEq hN
  dsimp only
  intro hContour q a δ hq ha hQ
  let _ : NeZero q := ⟨hq.ne'⟩
  let L := log (N:ℝ)
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  let Q := (q:ℝ)*(1+|δ| * (N:ℝ))
  let S := friableCountReal N y
  have hL₀ : 0<L := zero_lt_one.trans_le hL₁
  have hS : 0≤S := by unfold S friableCountReal; positivity
  have hYlog : 1≤log y := by
    simpa only [log_exp] using log_le_log (exp_pos (1:ℝ)) hY₁
  have hN₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hx : (N:ℝ)^((1:ℝ)/2)≤N :=
    (rpow_le_rpow_of_exponent_le hN₁ (by norm_num)).trans_eq (rpow_one _)
  have hα₁ : α≤1 := (hA N hx le_rfl).2.trans hb.le
  have hQ₁ : 1≤Q := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hq) (le_add_of_nonneg_right (by positivity))
  have hQ₀ : 0<Q := zero_lt_one.trans_le hQ₁
  let M := (S:ℂ)*smoothMajorModel q α y (δ*N) (a:ZMod q)
  let V := smoothMajorSourcePrincipal N y δ q a
  let E := smoothCircleWave N y ((a:ℝ)/q+δ)
  have hPr' : ‖V-M‖≤P*S*Q^(ε-α)*(log y/L) :=
    hPr N δ q a hx le_rfl hq.ne' ha hQ
  have hR' : ‖E-V‖≤R*S/L^(H+1) := by
    apply hRem _ q a δ hq hQ
    have h1 : H+1+3*H=4*H+1 := by omega
    have h2 : 2*(H+1+3*H+1)=2*(4*H+2) := by omega
    simpa only [h1,h2] using hContour
  have hPow : (L^H)⁻¹≤Q^(ε-α) :=
    (inv_anti₀ hQ₀ hQ).trans ((rpow_neg_one Q).symm.le.trans
      (rpow_le_rpow_of_exponent_le hQ₁ (by linarith)))
  have hScale : (L^(H+1))⁻¹≤Q^(ε-α)*(log y/L) := by
    rw [pow_succ, mul_inv]
    apply mul_le_mul hPow ?_ (inv_nonneg.mpr hL₀.le) (by positivity)
    rw [← one_div]
    exact div_le_div_of_nonneg_right hYlog hL₀.le
  have hScaleR : R*S/L^(H+1) ≤ R*S*(Q^(ε-α)*(log y/L)) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hScale (by positivity)
  rw [hScaleEq]
  change ‖E-M‖≤(R+P)*S*Q^(ε-α)*(log y/L)
  calc
    _ ≤ ‖E-V‖+‖V-M‖ := by simpa only [sub_add_sub_cancel] using norm_add_le (E-V) (V-M)
    _ ≤ R*S/L^(H+1)+P*S*Q^(ε-α)*(log y/L) := add_le_add hR' hPr'
    _ ≤ R*S*(Q^(ε-α)*(log y/L))+P*S*Q^(ε-α)*(log y/L) :=
      add_le_add hScaleR le_rfl
    _ = _ := by ring

end
end Patience.Sharp
