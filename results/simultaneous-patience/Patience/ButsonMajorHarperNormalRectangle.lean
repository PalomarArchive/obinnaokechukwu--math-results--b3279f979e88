module
public import Patience.ButsonMajorHarperNormalEnvelope
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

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

/-- Nonvanishing for the actual Dirichlet L-function in the strict
left-edge rectangle of Harper Lemma 1. -/
def smoothHarperZeroFree {m : ℕ} (χ : DirichletCharacter ℂ m) (ε H : ℝ) : Prop :=
  ∀ [NeZero m], ∀ z : ℂ, 1-ε<z.re → |z.im|≤H → χ.LFunction z≠0

/-- Literal quantitative source input, using actual χ, conductor, and Λ.
D and B are the absolute cutoff exponent and implied constant of
Harper Lemma 1, respectively. -/
def smoothHarperLemmaOne (D : ℕ) (B : ℝ) : Prop :=
  ∀ (m : ℕ), 0<m → ∀ χ : DirichletCharacter ℂ m, χ≠1 →
    ∀ (y ε H σ t : ℝ), 0<ε → ε≤1/2 → 4≤H →
      (H*(χ.conductor:ℝ))^D≤y → 0≤σ → σ<1 → |t|≤H/2 →
      smoothHarperZeroFree χ ε H →
      ‖smoothCharacterMangoldtMoment y χ (smoothPerronLine σ t)‖≤
        B*smoothHarperLemmaOneEnvelope y ε σ H m χ.conductor

/-- Actual normal-character contour bound at the major-wave scale.
The only premises are the published Lemma 1 input and actual
nonvanishing in the displayed rectangle. No asserted proof of either. -/
theorem smoothCharacterContour_normal_cutoff33_of_rectangle {κ D : ℕ}
    (hκ : 536≤κ) (hD : 302*D≤κ) {B : ℝ} (hB : 0<B)
    (hHarper : smoothHarperLemmaOne D B) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let L := log (N:ℝ)
      let y := saddleCutoff κ N
      let T := L^268
      ∀ x : ℝ, (N:ℝ)^((1:ℝ)/2)≤x → x≤N →
        ∀ (m : ℕ), 0<m → (m:ℝ)≤L^33 →
          ∀ χ : DirichletCharacter ℂ m, χ≠1 →
            smoothHarperZeroFree χ (5*c/(4*log y)) (2*T) →
            ‖smoothCharacterContour x y (smoothSaddle x y) T χ‖≤
              C*friableCountReal x y/L^133 := by
  obtain ⟨c,hc,hEnv⟩ := smoothHarperLemmaOneEnvelope_cutoff33 hκ hB
  obtain ⟨C,hC,hCont⟩ := smoothCharacterContour_normal_cutoff33_of_mangoldt hκ hc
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
  let T := l^268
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
    have h := pow_le_pow_right₀ hl₁ (show 1≤268 by norm_num)
    rw [pow_one] at h
    change l≤T at h
    linarith
  have ha := (hWin x hxL hxU).1
  have ha₁ := (hWin x hxL hxU).2.trans_lt hb
  have hr : 0<χ.conductor :=
    Nat.pos_of_ne_zero fun h => hm.ne' ((DirichletCharacter.conductor_eq_zero_iff_level_eq_zero).mp h)
  have hrm := Nat.le_of_dvd hm χ.conductor_dvd_level
  have hrL : (χ.conductor:ℝ)≤l^33 :=
    (show (χ.conductor:ℝ)≤m by exact_mod_cast hrm).trans hml
  have hHr : (2*T)*(χ.conductor:ℝ)≤l^302 := by
    calc
      _ ≤ (l*T)*l^33 := mul_le_mul
        (mul_le_mul_of_nonneg_right hL₂ hT.le) hrL (by positivity) (by positivity)
      _ = l^302 := by
        unfold T
        rw [← pow_succ',← pow_add]
  have hPow : ((2*T)*(χ.conductor:ℝ))^D≤y := by
    calc
      _ ≤ (l^302)^D := pow_le_pow_left₀ (by positivity) hHr D
      _ = l^(302*D) := (pow_mul _ _ _).symm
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

/-- Exact geometric embedding of the rectangular zero-free test in
Harper's level-dependent region. It needs only the assertion that
zeros in that region are real, plus the actual real-interval exclusion. -/
theorem smoothHarperZeroFree_of_real_only_region {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {ε H ρ : ℝ} (hm : 0<m) (hε : 0<ε)
    (hW : ε*log ((m:ℝ)*(2+H))≤ρ)
    (hOnly : ∀ z : ℂ, 1-ρ/log ((m:ℝ)*(2+|z.im|))≤z.re →
      χ.LFunction z=0 → z.im=0)
    (hReal : ∀ β : ℝ, 1-ε<β → χ.LFunction (β:ℂ)≠0) :
    smoothHarperZeroFree χ ε H := by
  intro inst z hz ht hn
  have hm₁ : (1:ℝ)≤m := by exact_mod_cast hm
  have hm₀ : (0:ℝ)<m := zero_lt_one.trans_le hm₁
  have harg : (1:ℝ)<(m:ℝ)*(2+|z.im|) := by
    have h := mul_le_mul_of_nonneg_right hm₁
      (show 0≤2+|z.im| by positivity)
    linarith [abs_nonneg z.im]
  have hl : 0<log ((m:ℝ)*(2+|z.im|)) := log_pos harg
  have hL := log_le_log (zero_lt_one.trans harg)
    (mul_le_mul_of_nonneg_left (add_le_add_right ht 2) hm₀.le)
  have hε₀ : ε≤ρ/log ((m:ℝ)*(2+|z.im|)) := (le_div_iff₀ hl).mpr
    ((mul_le_mul_of_nonneg_left hL hε.le).trans hW)
  have hi := hOnly z (by linarith) hn
  have he : (z.re:ℂ)=z := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · simpa only [Complex.ofReal_im] using hi.symm
  exact hReal z.re hz (by rw [he]; exact hn)

end
end Patience.Sharp
