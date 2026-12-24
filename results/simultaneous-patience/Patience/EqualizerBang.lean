module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open Matrix
open scoped Matrix BigOperators
namespace Patience
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- ±1 encoded by a single Boolean to make the sign search finite. -/
@[expose] public def choiceSign (b : Bool) : ℝ := if b then 1 else -1

/-- Candidate target before rounding, at unit-sign amplitude a. -/
@[expose] public noncomputable def signedTarget (U : Matrix ι κ ℝ) (c : κ → ℝ)
    (a : ℝ) (s : ι → Bool) : κ → ℝ := fun j => c j + a * ∑ i, choiceSign (s i) * U i j

private theorem choiceSign_not (b : Bool) : choiceSign (!b) = -choiceSign b := by
  cases b <;> norm_num [choiceSign]

private theorem choiceSign_sq (b : Bool) : choiceSign b ^ 2 = 1 := by
  cases b <;> norm_num [choiceSign]

omit [Fintype κ] in
private theorem signedTarget_flip [DecidableEq ι] (U : Matrix ι κ ℝ) (c : κ → ℝ) (a : ℝ)
    (s : ι → Bool) (i : ι) (j : κ) :
    signedTarget U c a (Function.update s i (!s i)) j =
      signedTarget U c a s j - 2 * a * choiceSign (s i) * U i j := by
  let f (b : ι → Bool) (t : ι) := choiceSign (b t) * U t j
  have hs (b : ι → Bool) : ∑ t, f b t = ∑ t ∈ Finset.univ.erase i, f b t + f b i := by
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have he : ∑ t ∈ Finset.univ.erase i, f (Function.update s i (!s i)) t =
      ∑ t ∈ Finset.univ.erase i, f s t := by
    apply Finset.sum_congr rfl
    intro t ht
    simp [f, Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  change c j + a * (∑ t, f (Function.update s i (!s i)) t) = c j + a * (∑ t, f s t) - _
  rw [hs (Function.update s i (!s i)), hs s, he]
  simp only [f, Function.update_self, choiceSign_not]
  ring

/-- The exact change in squared norm under a single flip. -/
public theorem flip_energy [DecidableEq ι] (U : Matrix ι κ ℝ) (c : κ → ℝ) (a : ℝ)
    (s : ι → Bool) (i : ι) :
    (∑ j, signedTarget U c a (Function.update s i (!s i)) j ^ 2) =
      (∑ j, signedTarget U c a s j ^ 2) + (4 * a^2) * (∑ j, U i j ^ 2) -
        (4 * a * choiceSign (s i)) * (U i ⬝ᵥ signedTarget U c a s) := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [signedTarget_flip]
  linear_combination (4 * a^2 * U i j ^ 2) * choiceSign_sq (s i)

/-- Bang's sign flip gives a single target simultaneously far from all row
hyperplanes, with the sign of each pairing certified. -/
public theorem exists_signed_margin (U : Matrix ι κ ℝ) (c : κ → ℝ) (a : ℝ) (ha : 0 < a) :
    ∃ s : ι → Bool, ∀ i, a * (∑ j, U i j ^ 2) ≤
      choiceSign (s i) * (U i ⬝ᵥ signedTarget U c a s) := by
  classical
  let energy (s : ι → Bool) := ∑ j, signedTarget U c a s j ^ 2
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ energy Finset.univ_nonempty
  refine ⟨s, fun i => ?_⟩
  have hh := hs (Function.update s i (!s i)) (Finset.mem_univ _)
  dsimp only [energy] at hh
  rw [flip_energy] at hh
  by_contra! h
  have hp := mul_pos (by positivity : 0 < 4*a) (sub_pos.mpr h)
  linarith only [hh, show 0 < 4 * a ^ 2 * (∑ j, U i j ^ 2) -
    4 * a * choiceSign (s i) * (U i ⬝ᵥ signedTarget U c a s) by
      convert! hp using 1; ring]


private theorem abs_choice (b : Bool) : |choiceSign b| = 1 := by
  cases b <;> norm_num [choiceSign]

private theorem bounded_dot {v w : κ → ℝ} {T : ℝ}
    (hv : ∀ j, |v j| ≤ 1) (hw : ∀ j, |w j| ≤ T) :
    |v ⬝ᵥ w| ≤ (Fintype.card κ : ℝ) * T := by
  calc |∑ j, v j * w j| ≤ ∑ j, |v j * w j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _j : κ, T := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hv j) (abs_nonneg _)).trans (by simpa using hw j)
    _ = _ := by simp

private theorem round_le_round {a b : ℝ} (h : a ≤ b) : round a ≤ round b := by
  rw [round_eq, round_eq]
  exact Int.floor_le_floor (by linarith)

/-- Integral targets in the prescribed box, robust simultaneously to every
binary subtraction on every row. The squared-norm maximizer provides an
existence proof; it is not used as a polynomial-time sign-search algorithm. -/
public theorem exists_rounded_robust [Nonempty ι] (U : Matrix ι ι ℝ) (c : ι → ℤ)
    (hU : ∀ i j, |U i j| ≤ 1) (henergy : ∀ i, 1 ≤ ∑ j, U i j ^ 2) :
    ∃ v : ι → ℤ, (∀ j, c j ≤ v j ∧ v j ≤ c j + 16 * (Fintype.card ι : ℤ)^2) ∧
    ∃ s : ι → Bool, ∀ i (b : ι → Bool),
      13 * (Fintype.card ι : ℝ) / 2 ≤
        choiceSign (s i) * (U i ⬝ᵥ (fun j => (v j : ℝ) - (if b j then 1 else 0))) := by
  let m : ℝ := Fintype.card ι
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  let center : ι → ℝ := fun j => c j + 8*m^2
  obtain ⟨s, hs⟩ := exists_signed_margin U center (8*m) (by positivity)
  let z := signedTarget U center (8*m) s
  refine ⟨fun j => round (z j), fun j => ?_, s, fun i b => ?_⟩
  · have hb := bounded_dot (v := fun i => choiceSign (s i)) (w := fun i => U i j)
      (fun _ => (abs_choice _).le) (fun i => hU i j)
    change |∑ i, choiceSign (s i) * U i j| ≤ m * 1 at hb
    rw [mul_one, abs_le] at hb
    have hl : (c j : ℝ) ≤ z j := by
      dsimp [z, signedTarget, center]
      nlinarith [mul_le_mul_of_nonneg_left hb.1 (le_of_lt hm)]
    have hu : z j ≤ ((c j + 16 * (Fintype.card ι : ℤ)^2 : ℤ) : ℝ) := by
      push_cast
      change center j + 8*m*(∑ i, choiceSign (s i)*U i j) ≤ (c j : ℝ) + 16*m^2
      dsimp [center]
      nlinarith [mul_le_mul_of_nonneg_left hb.2 (le_of_lt hm)]
    exact ⟨by simpa only [round_intCast] using round_le_round hl,
      by simpa only [round_intCast] using round_le_round hu⟩
  · let w : ι → ℝ := fun j => (round (z j) : ℝ) - (if b j then 1 else 0)
    have hw (j : ι) : |w j - z j| ≤ 3/2 := by
      have hr := abs_le.mp (abs_sub_round (z j))
      rw [abs_le]; dsimp [w]; split <;> constructor <;> linarith
    have hbound := bounded_dot (v := U i) (w := fun j => w j - z j) (hU i) hw
    have herr : U i ⬝ᵥ (fun j => w j - z j) = U i ⬝ᵥ w - U i ⬝ᵥ z := by
      simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [herr] at hbound
    have hb := abs_le.mp hbound
    have hmarg : 8*m ≤ choiceSign (s i) * (U i ⬝ᵥ z) :=
      le_trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (henergy i) (by positivity : 0 ≤ 8*m)) (hs i)
    change 13*m/2 ≤ choiceSign (s i) * (U i ⬝ᵥ w)
    change -(m*(3/2)) ≤ _ ∧ _ ≤ m*(3/2) at hb
    rcases mul_self_eq_one_iff.mp (by simpa [pow_two] using choiceSign_sq (s i) :
      choiceSign (s i) * choiceSign (s i) = 1) with he | he <;>
      rw [he] at hmarg ⊢ <;> linarith

end Patience
