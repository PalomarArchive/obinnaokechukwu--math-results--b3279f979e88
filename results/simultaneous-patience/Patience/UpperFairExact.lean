module
public import Patience.UpperFairStationary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact stationary half-value tests -/
open Matrix Set Filter
open scoped Matrix BigOperators Topology
namespace Patience.Fair
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

public theorem eventual_stationary (G : Game ι κ) (x : ι → ℝ) (y : κ → ℝ)
    (hx : IsMixed x) (hy : IsMixed y) :
    eventualWin G (stationary x hx) (stationary y hy) =
      mean x y G.win/(mean x y G.win+mean x y G.loss) := by
  let w := mean x y G.win
  let a := w + mean x y G.loss
  let r := 1-a
  have hw : 0 ≤ w := mean_nonneg x y hx hy G.win_nn
  have hwa : w ≤ a := le_add_of_nonneg_right (mean_nonneg x y hx hy G.loss_nn)
  have ha : 0 ≤ a := hw.trans hwa
  have hr : mean x y G.repeat = r := mean_repeat G hx hy
  have hr0 : 0 ≤ r := hr ▸ (mean_nonneg x y hx hy (f := G.repeat) (fun i j => sub_nonneg.mpr (G.sum_le i j)))
  have he : (w/a)*a = w := by
    by_cases haz : a=0
    · have hwz : w=0 := le_antisymm (hwa.trans_eq haz) hw; simp [haz,hwz]
    · exact div_mul_cancel₀ _ haz
  have hb : ∀ n h, winBy G (stationary x hx) (stationary y hy) n h = (w/a)*(1-r^n) := by
    intro n; induction n with
    | zero => intro h; simp [winBy]
    | succ n ih =>
      intro h
      change mean x y (fun i j => G.win i j + G.repeat i j * winBy G (stationary x hx) (stationary y hy) n ((i,j)::h)) = _
      simp only [ih]
      rw [mean_add x y G.win _,mean_mul_const,hr,pow_succ]
      change w + r*(w/a*(1-r^n)) = _
      have hsum : r+a=1 := by dsimp [r]; ring
      linear_combination -he + (w/a)*hsum
  change eventualWin _ _ _ = w/a
  have hle := eventual_le_of_winBy_le G (stationary x hx) (stationary y hy) (a := w/a) (fun n => by
    rw [hb]; exact mul_le_of_le_one_right (div_nonneg hw ha) (sub_le_self _ (pow_nonneg hr0 _)))
  apply le_antisymm hle
  rcases ha.eq_or_lt with hzero|hap
  · rw [← hzero,div_zero]; exact (winBy_mem _ _ _ 0 []).1.trans (winBy_le_eventual _ _ _ 0)
  · have hr1 : r < 1 := by dsimp [r]; linarith
    have ht : Tendsto (fun n : ℕ => (w/a)*(1-r^n)) atTop (𝓝 (w/a)) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)).const_mul (w/a)
    exact le_of_tendsto_of_tendsto' ht tendsto_const_nhds (fun n => (hb n []).symm ▸ winBy_le_eventual G (stationary x hx) (stationary y hy) n)

public theorem pureMixed {α : Type*} [Fintype α] [DecidableEq α] (i : α) :
    IsMixed (Pi.single i (1:ℝ)) := by
  exact ⟨by intro j; by_cases h : i=j <;> simp [h,Ne.symm], by simp⟩

public theorem mean_pure_col [DecidableEq κ] (x : ι → ℝ) (j : κ) (A : Matrix ι κ ℝ) :
    mean x (Pi.single j (1:ℝ)) A = (x ᵥ* A) j := by
  rw [mean_by_cols]; exact (single_one_dotProduct j (x ᵥ* A))

public theorem mean_pure_row [DecidableEq ι] (i : ι) (y : κ → ℝ) (A : Matrix ι κ ℝ) :
    mean (Pi.single i (1:ℝ)) y A = (A *ᵥ y) i := by
  rw [mean_by_rows]; exact (single_one_dotProduct i (A *ᵥ y))

/-- Sharp row test, including necessity of positive absorption against every pure column. -/
public theorem rowHalf_iff [Nonempty κ] (G : Game ι κ) (x : ι → ℝ) (hx : IsMixed x) :
    RowHalf G x hx ↔ RowLocal G x := by
  classical
  refine ⟨fun h => ?_,rowHalf_of_local G x hx⟩
  have htest (j : κ) := h (stationary (Pi.single j 1) (pureMixed j))
  simp_rw [eventual_stationary,mean_pure_col] at htest
  have ha (j : κ) : 0 < (x ᵥ* G.win) j + (x ᵥ* G.loss) j := by
    have hw := mean_nonneg x _ hx (pureMixed j) G.win_nn
    have hl := mean_nonneg x _ hx (pureMixed j) G.loss_nn
    rw [mean_pure_col] at hw hl
    refine lt_of_le_of_ne (add_nonneg hw hl) ?_
    intro he; have hh := htest j; rw [← he,div_zero] at hh; norm_num at hh
  exact ⟨fun j => by have hh := (le_div_iff₀ (ha j)).1 (htest j); linarith,ha⟩

/-- The column may allow indefinite repetition. -/
public theorem colHalf_iff (G : Game ι κ) (y : κ → ℝ) (hy : IsMixed y) :
    ColHalf G y hy ↔ ColLocal G y := by
  classical
  refine ⟨fun h i => ?_,colHalf_of_local G y hy⟩
  have ht := h (stationary (Pi.single i 1) (pureMixed i))
  rw [eventual_stationary,mean_pure_row,mean_pure_row] at ht
  have hw := mean_nonneg _ y (pureMixed i) hy G.win_nn
  have hl := mean_nonneg _ y (pureMixed i) hy G.loss_nn
  rw [mean_pure_row] at hw hl
  rcases (add_nonneg hw hl).eq_or_lt with he|hpos
  · linarith
  · have hh := (div_le_iff₀ hpos).1 ht; linarith

end Patience.Fair
