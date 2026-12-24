module
public import Patience.UpperFairGame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Stationary strategies, absorption and arbitrary behavioral replies -/
open Matrix Set Filter
open scoped Matrix BigOperators Topology
namespace Patience.Fair
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

public theorem mean_nonneg (x : ι → ℝ) (y : κ → ℝ) (hx : IsMixed x) (hy : IsMixed y)
    {f : ι → κ → ℝ} (h : ∀ i j, 0 ≤ f i j) : 0 ≤ mean x y f :=
  (mean_const hx hy 0) ▸ mean_mono hx hy h

public theorem mean_by_cols (x : ι → ℝ) (y : κ → ℝ) (f : Matrix ι κ ℝ) :
    mean x y f = ∑ j, y j*(x ᵥ* f) j := by
  simp only [mean,Matrix.vecMul,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl
  intro j _; exact Finset.sum_congr rfl (fun _ _ => by ring)

public theorem mean_by_rows (x : ι → ℝ) (y : κ → ℝ) (f : Matrix ι κ ℝ) :
    mean x y f = ∑ i, x i*(f *ᵥ y) i := by
  simp only [mean,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro i _; congr 1; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- A fixed row must secure each column and cause strictly positive
absorption there; a fixed column need only secure each row. -/
@[expose] public def RowLocal (G : Game ι κ) (x : ι → ℝ) : Prop :=
  (∀ j, (x ᵥ* G.loss) j ≤ (x ᵥ* G.win) j) ∧
    ∀ j, 0 < (x ᵥ* G.win) j + (x ᵥ* G.loss) j

@[expose] public def ColLocal (G : Game ι κ) (y : κ → ℝ) : Prop :=
  ∀ i, (G.win *ᵥ y) i ≤ (G.loss *ᵥ y) i

/-- Every adaptive column policy, observing both players' entire history. -/
@[expose] public def RowHalf (G : Game ι κ) (x : ι → ℝ) (hx : IsMixed x) : Prop :=
  ∀ y : Policy ι κ κ, 1/2 ≤ eventualWin G (stationary x hx) y

@[expose] public def ColHalf (G : Game ι κ) (y : κ → ℝ) (hy : IsMixed y) : Prop :=
  ∀ x : Policy ι κ ι, eventualWin G x (stationary y hy) ≤ 1/2

public theorem colHalf_of_local (G : Game ι κ) (y : κ → ℝ) (hy : IsMixed y)
    (hc : ColLocal G y) : ColHalf G y hy := by
  intro x
  apply eventual_le_of_winBy_le
  suffices h : ∀ n h, winBy G x (stationary y hy) n h ≤ 1/2 from fun n => h n []
  intro n; induction n with
  | zero => intro h; change (0:ℝ) ≤ 1/2; norm_num
  | succ n ih =>
    intro h; let a := x.play h
    have ha : IsMixed a := x.mixed h
    have hwl : mean a y G.win ≤ mean a y G.loss := by
      rw [mean_by_rows,mean_by_rows]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (ha.1 i)
    calc
      _ ≤ mean a y (fun i j => G.win i j + G.repeat i j*(1/2)) :=
        mean_mono ha hy fun i j => add_le_add_right (mul_le_mul_of_nonneg_left (ih _)
          (sub_nonneg.mpr (G.sum_le i j))) _
      _ ≤ _ := by
        rw [mean_add a y G.win _,mean_mul_const,mean_repeat G ha hy]; linarith

public theorem rowHalf_of_local [Nonempty κ] (G : Game ι κ) (x : ι → ℝ) (hx : IsMixed x)
    (hr : RowLocal G x) : RowHalf G x hx := by
  classical
  let a (j : κ) := (x ᵥ* G.win) j + (x ᵥ* G.loss) j
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
  let δ := a j
  have hd : 0 < δ := hr.2 j
  have hdle (t : κ) : δ ≤ a t := by
    exact hj t (Finset.mem_univ t)
  have hcap (y : κ → ℝ) (hy : IsMixed y) :
      δ ≤ mean x y G.win + mean x y G.loss := by
    rw [mean_by_cols,mean_by_cols,← Finset.sum_add_distrib]
    calc δ = ∑ t, y t * δ := by rw [← Finset.sum_mul,hy.2,one_mul]
         _ ≤ _ := Finset.sum_le_sum fun t _ => by rw [←mul_add]; exact mul_le_mul_of_nonneg_left (hdle t) (hy.1 t)
  have hd1 : δ ≤ 1 := by
    have h := mean_nonneg x (Pi.single j (1:ℝ)) hx
      (show IsMixed (Pi.single j (1:ℝ)) from ⟨by intro t; by_cases ht : j=t <;> simp [ht,Ne.symm], by simp⟩)
      (fun i t => sub_nonneg.mpr (G.sum_le i t))
    have hyj : IsMixed (Pi.single j (1:ℝ)) := ⟨by intro t; by_cases ht : j=t <;> simp [ht,Ne.symm], by simp⟩
    change 0 ≤ mean x _ G.repeat at h
    rw [mean_repeat G hx hyj] at h
    linarith only [h,hcap _ hyj]
  let r := 1-δ
  have hr0 : 0 ≤ r := sub_nonneg.mpr hd1
  have hr1 : r < 1 := by dsimp [r]; linarith
  intro y
  have hb : ∀ n h, (1-r^n)/2 ≤ winBy G (stationary x hx) y n h := by
    intro n; induction n with
    | zero => intro h; simp [winBy]
    | succ n ih =>
      intro h; let z := y.play h; have hz : IsMixed z := y.mixed h
      have hwl : mean x z G.loss ≤ mean x z G.win := by
        rw [mean_by_cols,mean_by_cols]
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hr.1 j) (hz.1 j)
      have hrepeat : mean x z G.repeat ≤ r := by rw [mean_repeat G hx hz]; dsimp [r]; linarith only [hcap z hz]
      calc
        _ ≤ mean x z (fun i j => G.win i j + G.repeat i j*((1-r^n)/2)) := by
          rw [mean_add x z G.win _,mean_mul_const,pow_succ]
          have h := mul_le_mul_of_nonneg_left hrepeat (pow_nonneg hr0 n)
          rw [mean_repeat G hx hz] at h ⊢; linarith only [h,hwl]
        _ ≤ _ := mean_mono hx hz fun i j => add_le_add_right
          (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr (G.sum_le i j))) _
  have ht : Tendsto (fun n : ℕ => (1-r^n)/2) atTop (𝓝 ((1:ℝ)/2)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)).div_const 2
  exact le_of_tendsto_of_tendsto' ht tendsto_const_nhds (fun n => (hb n []).trans (winBy_le_eventual _ _ _ n))

end Patience.Fair
