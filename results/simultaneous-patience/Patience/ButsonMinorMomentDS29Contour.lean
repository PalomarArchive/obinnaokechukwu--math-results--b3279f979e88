module
public import Patience.ButsonMinorMomentDS29
public import Patience.ButsonMinorPointCharacterMajorCombined
public import Patience.ButsonMajorHeightSource

/-! The explicit remaining published analytic leaf for the
degree-one 29/10 moment: the genuine nonprincipal contour. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter Set
open scoped Topology
noncomputable section

/-- Genuine fixed-log nonprincipal character contour at H=2001.
The exponents are the exact values in the checked source wave
consumer, not a presumed major-wave approximation. -/
def SmoothMomentNonprincipalContour (κ : ℕ) (K : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, let L := log (X:ℝ)
    let y := saddleCutoff κ X
    let T := L^16012
    ∀ x : ℝ, (X:ℝ)^((1:ℝ)/2)≤x → x≤X →
      ∀ m : ℕ, 0<m → (m:ℝ)≤L^2001 →
        ∀ χ : DirichletCharacter ℂ m, χ≠1 →
          ‖smoothCharacterContour x y (smoothSaddle x y) T χ‖ ≤
            K*friableCountReal x y/L^8005

/-- The actual normalized model and the already verified
character expansion yield the genuine pointwise bound from
the nonprincipal contour statement alone. -/
theorem smoothMomentMajorDecay_of_nonprincipal_contour {κ : ℕ} (hκ : 45000≤κ)
    {K : ℝ} (hK : 0≤K) (hContour : SmoothMomentNonprincipalContour κ K) :
    ∃ D : ℝ, 0<D ∧ SmoothMomentMajorDecay κ D := by
  obtain ⟨C,hC,hWave⟩ := smoothCircleWave_major_polylog_of_character_contour
    (H:=2001) (show 4*(4*2001+2)≤κ by omega)
    (show (0:ℝ)<1/100 by norm_num) (show (1:ℝ)/100<1/2 by norm_num) hK
  obtain ⟨A,hA,hModel⟩ := smoothMajorModel_norm_le (show (0:ℝ)<1/100 by norm_num)
  refine ⟨C+A,by positivity,?_⟩
  have hk : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hk
  have hk' : (45000:ℝ)≤κ := by exact_mod_cast hκ
  have hLow : (99:ℝ)/100<1-1/(κ:ℝ) := by
    have h := (div_lt_iff₀ hk0).2 (show (1:ℝ)<(1/100)*κ by linarith)
    linarith
  let b : ℝ := 1-1/(2*(κ:ℝ))
  have hb0 : 0<b := by
    have h : 1/(2*(κ:ℝ))<1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    dsimp [b]; linarith
  have hb1 : b<1 := by
    have h : 0<1/(2*(κ:ℝ)) := by positivity
    dsimp [b]; linarith
  have hb : 1-1/(κ:ℝ)<b := by
    have h := (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1)
      (by positivity : (0:ℝ)<2*(κ:ℝ)) hk0).2 (show (κ:ℝ)<2*κ by linarith)
    dsimp [b]; linarith
  have ht : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE := (threeSmoothErrorScale_tendsto hk).eventually
    (eventually_le_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [hWave,hContour,smoothSaddle_eventually_lower_test hk (by norm_num) hLow,
    smoothSaddle_eventually_upper_test hk hb0 hb1 hb,ht.eventually_ge_atTop 2,hE,
    eventually_ge_atTop (1:ℕ)] with X hWave hContour hα0 hα1 hL hE hX
  dsimp only
  intro a q hq hqZ haq ha θ hθ
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let δ := θ-(a:ℝ)/q
  let H := (q:ℝ)*(1+|δ| *(X:ℝ))
  let Ψ : ℝ := (friables X y).card
  have he : θ=(a:ℝ)/q+δ := by dsimp [δ]; ring
  have hH := smoothSourceArc_height (show 0<X from hX) hq hqZ hθ
  have hHH : H≤(log (X:ℝ))^2001 := by
    refine hH.trans ?_
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hL (by positivity)).trans_eq (by ring)
  have hContour' := hWave (by
    simpa only [SmoothMomentNonprincipalContour,Nat.reduceMul,Nat.reduceAdd] using hContour)
    q a δ hq ha hHH
  let _ : NeZero q := ⟨hq.ne'⟩
  let Z := smoothMajorModel q α y (δ*(X:ℝ)) (a:ZMod q)
  have hαP : 0<α := by dsimp [α]; linarith
  have hα' : α≤1 := by dsimp [α]; linarith
  have haUnit : IsUnit (a:ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hM := hModel q α y (δ*(X:ℝ)) hαP hα' (a:ZMod q) haUnit
  have hAbs : |δ*(X:ℝ)|=|δ| *(X:ℝ) :=
    (abs_mul δ (X:ℝ)).trans (congrArg (fun z : ℝ => |δ| * z)
      (abs_of_nonneg (Nat.cast_nonneg X)))
  rw [hAbs] at hM
  have hql : (1:ℝ)≤q := by exact_mod_cast hq
  have hH1 : 1≤H := by
    calc
      1 ≤ (q:ℝ) := hql
      _ = (q:ℝ)*1 := (mul_one _).symm
      _ ≤ H := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg (abs_nonneg δ) (Nat.cast_nonneg X)))
        (Nat.cast_nonneg q)
  have hH0 := zero_lt_one.trans_le hH1
  have hP : H^((1:ℝ)/100-α)≤H^((1:ℝ)/40-1) :=
    rpow_le_rpow_of_exponent_le hH1 (by dsimp [α]; linarith)
  have hE' : threeSmoothErrorScale κ X≤1 := hE
  rw [show friableCountReal (X:ℝ) y = Ψ by
    unfold friableCountReal Ψ
    rw [Nat.floor_natCast]] at hContour'
  change ‖smoothCircleWave X y ((a:ℝ)/q+δ)-(Ψ:ℂ)*Z‖≤
    C*Ψ*H^((1:ℝ)/100-α)*threeSmoothErrorScale κ X at hContour'
  have hΨ : 0≤Ψ := by dsimp [Ψ]; positivity
  have hMr : ‖(Ψ:ℂ)*Z‖≤Ψ*(A*H^((1:ℝ)/40-1)) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hΨ]
    have hM' : ‖Z‖≤A*H^((1:ℝ)/100-α) := by
      rw [show (1:ℝ)/100-α= -α+1/100 by ring]
      exact hM
    exact mul_le_mul_of_nonneg_left (hM'.trans (mul_le_mul_of_nonneg_left hP hA.le)) hΨ
  rw [he]
  calc
    _ = ‖(smoothCircleWave X y ((a:ℝ)/q+δ)-(Ψ:ℂ)*Z)+(Ψ:ℂ)*Z‖ := by rw [sub_add_cancel]
    _ ≤ ‖smoothCircleWave X y ((a:ℝ)/q+δ)-(Ψ:ℂ)*Z‖+‖(Ψ:ℂ)*Z‖ := norm_add_le _ _
    _ ≤ C*Ψ*H^((1:ℝ)/100-α)*threeSmoothErrorScale κ X+Ψ*(A*H^((1:ℝ)/40-1)) :=
      add_le_add hContour' hMr
    _ ≤ C*Ψ*H^((1:ℝ)/100-α)*1+Ψ*(A*H^((1:ℝ)/40-1)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hE' (by positivity)) _
    _ ≤ C*Ψ*H^((1:ℝ)/40-1)+Ψ*(A*H^((1:ℝ)/40-1)) := by
      rw [mul_one]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hP (by positivity)) _
    _ = Ψ*((C+A)*H^((1:ℝ)/40-1)) := by ring
    _ = _ := by
      rw [show (a:ℝ)/q+δ-(a:ℝ)/q=δ by ring]
      change Ψ*((C+A)*H^((1:ℝ)/40-1)) =
        Ψ*((C+A)*((q:ℝ)*(1+(X:ℝ)*|δ|))^((1:ℝ)/40-1))
      rw [show H=(q:ℝ)*(1+(X:ℝ)*|δ|) by dsimp [H]; rw [mul_comm |δ|]]

/-- Source degree-one at p=29/10 after only the named genuine
nonprincipal contour is supplied. -/
theorem smoothSourceMomentEstimate_29_of_nonprincipal_contour {κ : ℕ} (hκ : 45000≤κ)
    {K : ℝ} (hK : 0≤K) (hContour : SmoothMomentNonprincipalContour κ K) :
    ∃ C : ℝ, 0<C ∧ SmoothSourceMomentEstimate κ C := by
  obtain ⟨D,hD,hMajor⟩ := smoothMomentMajorDecay_of_nonprincipal_contour hκ hK hContour
  exact smoothSourceMomentEstimate_29_of_major_decay hκ hD.le hMajor

end
end Patience.Sharp
