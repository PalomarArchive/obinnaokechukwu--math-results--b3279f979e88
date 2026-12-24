module
public import Patience.Equalizers
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single live-state reachability game

Policies see the entire public history of the two past actions. Finite-horizon
win probabilities branch over both actual moves; the supremum is the
probability of eventual win, giving no credit for an infinite play.
-/
open Matrix Set
open scoped Matrix BigOperators
namespace Patience.Fair
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Transition probabilities from the live state; remaining mass repeats. -/
public structure Game (ι κ : Type*) where
  win : Matrix ι κ ℝ
  loss : Matrix ι κ ℝ
  win_nn : ∀ i j, 0 ≤ win i j
  loss_nn : ∀ i j, 0 ≤ loss i j
  sum_le : ∀ i j, win i j + loss i j ≤ 1

@[expose] public def Game.repeat (G : Game ι κ) (i : ι) (j : κ) : ℝ :=
  1-(G.win i j + G.loss i j)

/-- Conditional independent actions given the observed history. -/
@[expose] public def mean (x : ι → ℝ) (y : κ → ℝ) (f : ι → κ → ℝ) : ℝ :=
  ∑ i, x i * ∑ j, y j * f i j

public theorem mean_mono {x : ι → ℝ} {y : κ → ℝ} (hx : IsMixed x) (hy : IsMixed y)
    {a b : ι → κ → ℝ} (h : ∀ i j, a i j ≤ b i j) : mean x y a ≤ mean x y b := by
  apply Finset.sum_le_sum; intro i _
  apply mul_le_mul_of_nonneg_left _ (hx.1 i)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h i j) (hy.1 j)

public theorem mean_const {x : ι → ℝ} {y : κ → ℝ} (hx : IsMixed x) (hy : IsMixed y) (c : ℝ) :
    mean x y (fun _ _ => c) = c := by
  simp only [mean,← Finset.sum_mul,hy.2,one_mul,hx.2]

public theorem mean_add (x : ι → ℝ) (y : κ → ℝ) (a b : ι → κ → ℝ) :
    mean x y (fun i j => a i j+b i j) = mean x y a + mean x y b := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

public theorem mean_mul_const (x : ι → ℝ) (y : κ → ℝ) (a : ι → κ → ℝ) (c : ℝ) :
    mean x y (fun i j => a i j*c) = mean x y a * c := by
  simp only [mean,← mul_assoc,← Finset.sum_mul]

public theorem mean_sub (x : ι → ℝ) (y : κ → ℝ) (a b : ι → κ → ℝ) :
    mean x y (fun i j => a i j-b i j) = mean x y a - mean x y b := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

public theorem mean_repeat (G : Game ι κ) {x : ι → ℝ} {y : κ → ℝ} (hx : IsMixed x) (hy : IsMixed y) :
    mean x y G.repeat = 1-(mean x y G.win+mean x y G.loss) := by
  change mean x y (fun i j => 1-(G.win i j+G.loss i j)) = _
  rw [mean_sub,mean_const hx hy,mean_add x y G.win G.loss]

/-- Policies on arbitrary finite histories; the current move is not revealed
before the other player moves. We list the most recent move first. -/
public structure Policy (ι κ α : Type*) [Fintype α] where
  play : List (ι × κ) → α → ℝ
  mixed : ∀ h, IsMixed (play h)

/-- The stationary policy ignoring history. -/
@[expose] public def stationary {α : Type*} [Fintype α] (x : α → ℝ) (hx : IsMixed x) :
    Policy ι κ α := ⟨fun _ => x,fun _ => hx⟩

/-- Exact probability of hitting win within at most n visits to the live state. -/
@[expose] public def winBy (G : Game ι κ) (x : Policy ι κ ι) (y : Policy ι κ κ) :
    ℕ → List (ι × κ) → ℝ
  | 0, _ => 0
  | n+1, h => mean (x.play h) (y.play h)
      (fun i j => G.win i j + G.repeat i j * winBy G x y n ((i,j)::h))

public theorem winBy_mem (G : Game ι κ) (x : Policy ι κ ι) (y : Policy ι κ κ) :
    ∀ n h, winBy G x y n h ∈ Icc 0 1 := by
  intro n; induction n with
  | zero => intro h; exact ⟨le_rfl,zero_le_one⟩
  | succ n ih =>
    intro h
    have hr (i j) : 0 ≤ G.repeat i j := sub_nonneg.mpr (G.sum_le i j)
    constructor
    · rw [← mean_const (x.mixed h) (y.mixed h) 0]; apply mean_mono (x.mixed h) (y.mixed h)
      intro i j; exact add_nonneg (G.win_nn i j) (mul_nonneg (hr i j) (ih _).1)
    · rw [← mean_const (x.mixed h) (y.mixed h) 1]; apply mean_mono (x.mixed h) (y.mixed h)
      intro i j
      have hmul := mul_le_mul_of_nonneg_left (ih ((i,j)::h)).2 (hr i j)
      dsimp [Game.repeat] at hmul ⊢; linarith only [hmul,G.loss_nn i j]

public theorem winBy_mono (G : Game ι κ) (x : Policy ι κ ι) (y : Policy ι κ κ)
    (h : List (ι × κ)) : Monotone (fun n => winBy G x y n h) := by
  apply monotone_nat_of_le_succ
  intro n; induction n generalizing h with
  | zero => exact (winBy_mem G x y 1 h).1
  | succ n ih =>
    apply mean_mono (x.mixed h) (y.mixed h)
    intro i j; exact add_le_add_right (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr (G.sum_le i j))) _

/-- Infinite nonabsorption is not a win. -/
@[expose] public noncomputable def eventualWin (G : Game ι κ) (x : Policy ι κ ι) (y : Policy ι κ κ) : ℝ :=
  sSup (range fun n => winBy G x y n [])

public theorem winBy_le_eventual (G : Game ι κ) (x : Policy ι κ ι) (y : Policy ι κ κ) (n : ℕ) :
    winBy G x y n [] ≤ eventualWin G x y :=
  le_csSup ⟨1,fun _ ⟨k,e⟩ => e ▸ (winBy_mem G x y k []).2⟩ ⟨n,rfl⟩

public theorem eventual_le_of_winBy_le (G : Game ι κ) (x : Policy ι κ ι) (y : Policy ι κ κ)
    {a : ℝ} (h : ∀ n, winBy G x y n [] ≤ a) : eventualWin G x y ≤ a :=
  csSup_le (range_nonempty _) (fun _ ⟨n,e⟩ => e ▸ h n)

end Patience.Fair
