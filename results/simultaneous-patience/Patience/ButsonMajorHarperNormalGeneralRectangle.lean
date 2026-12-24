module
public import Patience.ButsonMajorHarperNormalRectangle
public import Patience.ButsonMajorHarperNormalGeneralEnvelope

/-! # Literal normal-character rectangle-to-contour bridge

The exact analytic assumptions are Harper's published Lemma 1
(arXiv:1208.5992v1, §3.1) and nonvanishing on its stated rectangle.
Neither assumption is a reformulation of the desired smooth contour.
The finite project does not yet prove Lemma 1 or the quantitative
Dirichlet zero-free region (Zeros Result 1(i)). -/

@[expose] public section
namespace Patience.Sharp
open Real Set Filter
open scoped Topology
noncomputable section

/-- Actual normal-character contour bound at the major-wave scale.
The only premises are the published Lemma 1 input and actual
nonvanishing in the displayed rectangle. No asserted proof of either. -/
theorem smoothCharacterContour_normal_polylog_of_rectangle {κ D W : ℕ}
    (hκ : 9≤κ) (hD : (W+2*(4*W+2)+1)*D≤κ) {B : ℝ} (hB : 0<B)
    (hHarper : smoothHarperLemmaOne D B) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let L := log (N:ℝ)
      let y := saddleCutoff κ N
      let T := L^(2*(4*W+2))
      ∀ x : ℝ, (N:ℝ)^((1:ℝ)/2)≤x → x≤N →
        ∀ (m : ℕ), 0<m → (m:ℝ)≤L^W →
          ∀ χ : DirichletCharacter ℂ m, χ≠1 →
            smoothHarperZeroFree χ (5*c/(4*log y)) (2*T) →
            ‖smoothCharacterContour x y (smoothSaddle x y) T χ‖≤
              C*friableCountReal x y/L^(4*W+1) := by
  obtain ⟨c,hc,hEnv⟩ := smoothHarperLemmaOneEnvelope_polylog (κ:=κ) (W:=W) (by omega) hB
  obtain ⟨C,hC,hCont⟩ := smoothCharacterContour_normal_polylog_of_mangoldt (H:=W) hκ hc
  have hk : 0<κ := by omega
  obtain ⟨b,hb,hWin⟩ := smoothSaddle_polylog_window (by omega : 8≤κ)
    (show (0:ℝ)<1/2 by norm_num)
  let L (N : ℕ) := log (N:ℝ)
  let Y (N : ℕ) := saddleCutoff κ N
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto Y atTop atTop := (tendsto_pow_atTop hk.ne').comp hL
  have hYL : Tendsto (fun N => log (Y N)) atTop atTop := tendsto_log_atTop.comp hY
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hEnv,hCont,hWin,hL.eventually_ge_atTop 2,hYL.eventually_ge_atTop (4*c)]
    with N hEnv hCont hWin hL₂ hL₀
  dsimp only
  intro x hxL hxU m hm hml χ hχ hZero
  let l := L N
  let y := Y N
  let T := l^(2*(4*W+2))
  let a := smoothSaddle x y
  let d := c/log y
  let ε := 5*c/(4*log y)
  have hl : 0<l := by linarith
  have hl₁ : 1≤l := by linarith
  have hy : 0<log y := by change 4*c≤log y at hL₀; linarith
  have hT : 0<T := by unfold T; positivity
  have hd : d≤1/4 := (div_le_iff₀ hy).mpr (by change 4*c≤log y at hL₀; linarith)
  have he : 0<ε := by unfold ε; positivity
  have he₁ : ε≤1/2 := by
    unfold ε
    apply (div_le_iff₀ (by positivity)).mpr
    change 4*c≤log y at hL₀
    linarith
  have hT₂ : 4≤2*T := by
    have h := pow_le_pow_right₀ hl₁ (show 1≤2*(4*W+2) by omega)
    rw [pow_one] at h
    change l≤T at h
    linarith
  have ha := (hWin x hxL hxU).1
  have ha₁ := (hWin x hxL hxU).2.trans_lt hb
  have hr : 0<χ.conductor :=
    Nat.pos_of_ne_zero fun h => hm.ne' ((DirichletCharacter.conductor_eq_zero_iff_level_eq_zero).mp h)
  have hrm := Nat.le_of_dvd hm χ.conductor_dvd_level
  have hrL : (χ.conductor:ℝ)≤l^W :=
    (show (χ.conductor:ℝ)≤m by exact_mod_cast hrm).trans hml
  have hHr : (2*T)*(χ.conductor:ℝ)≤l^(W+2*(4*W+2)+1) := by
    calc
      _ ≤ (l*T)*l^W := mul_le_mul
        (mul_le_mul_of_nonneg_right hL₂ hT.le) hrL (by positivity) (by positivity)
      _ = l^(W+2*(4*W+2)+1) := by
        unfold T
        rw [← pow_succ',← pow_add]
        congr 1
        omega
  have hPow : ((2*T)*(χ.conductor:ℝ))^D≤y := by
    calc
      _ ≤ (l^(W+2*(4*W+2)+1))^D := pow_le_pow_left₀ (by positivity) hHr D
      _ = l^((W+2*(4*W+2)+1)*D) := (pow_mul _ _ _).symm
      _ ≤ y := pow_le_pow_right₀ hl₁ hD
  apply hCont x hxL hxU m χ
  intro σ hσ t ht
  have hσ' : σ∈Icc (a-d) a := ⟨hσ.1,hσ.2.le⟩
  have hs : 0≤σ := by linarith [hσ'.1]
  have ht' : |t|≤2*T/2 := by
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact abs_le.mpr ht
  exact (hHarper m hm χ hχ y ε (2*T) σ t he he₁ hT₂ hPow hs
    (hσ'.2.trans_lt ha₁) ht' hZero).trans (hEnv x hxL hxU m χ.conductor hm hr hrm hml σ hσ')

/-- The exact high-moment normal character profile, common with the
A=2000 completed major arcs; the actual source cutoff requirement
is κ≥18014·D in addition to the comparator's κ≥45000. -/
theorem smoothCharacterContour_normal_cutoff2001_of_rectangle {κ D : ℕ}
    (hκ : 45000≤κ) (hD : 18014*D≤κ) {B : ℝ} (hB : 0<B)
    (hHarper : smoothHarperLemmaOne D B) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let L := log (N:ℝ)
      let y := saddleCutoff κ N
      let T := L^16012
      ∀ x : ℝ, (N:ℝ)^((1:ℝ)/2)≤x → x≤N →
        ∀ (m : ℕ), 0<m → (m:ℝ)≤L^2001 →
          ∀ χ : DirichletCharacter ℂ m, χ≠1 →
            smoothHarperZeroFree χ (5*c/(4*log y)) (2*T) →
            ‖smoothCharacterContour x y (smoothSaddle x y) T χ‖≤
              C*friableCountReal x y/L^8005 := by
  exact smoothCharacterContour_normal_polylog_of_rectangle (W:=2001)
    (by omega) hD hB hHarper

end
end Patience.Sharp
