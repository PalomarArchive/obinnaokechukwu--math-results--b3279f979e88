module

public import GraphSpectrum.Parameters
public import GraphSpectrum.Reuse
public import Mathlib.Algebra.Order.Floor.Div

@[expose] public section

/-!
# Integer rounding for zero-error simulation

In Proposition 7.1 the encoder starts with one copy of the input. At each
conversion we pad the current copies to a multiple of the input group size
and carry a single catalyst through all the groups.
-/

namespace GraphSpectrum
open Graph

/-- Sending the whole word as the side message gives a finite admissible count. -/
theorem sideCount_isLeast {X Y : Graph} (hX : Nonempty X.V) (hY : Nonempty Y.V) (n : ℕ) :
    IsLeast (admissibleCounts X Y n) (sideCount X Y n) := by
  apply isLeast_csInf
  refine ⟨(X.power n).card, ?_, ?_⟩
  · exact Fintype.card_pos_iff.mpr (power_nonempty hX n)
  · exact (X.power n).le_edgeless.trans (attach _ (power_nonempty hY n))

private def blockCopies (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => a * (blockCopies a b n ⌈/⌉ b)

private theorem padCopies {b : ℕ} (hb : 0 < b) (t : ℕ) : t ≤ b * (t ⌈/⌉ b) :=
  (ceilDiv_le_iff_le_mul hb).mp le_rfl

private theorem blockCopies_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < blockCopies a b n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have hpad := ih.trans_le (padCopies hb (blockCopies a b n))
    exact Nat.mul_pos ha (pos_of_mul_pos_right hpad (Nat.zero_le b))

private theorem blockCopies_step {a b : ℕ} (hb : 0 < b) (n : ℕ) :
    (blockCopies a b (n + 1) : ℝ) ≤ (a : ℝ) / b * blockCopies a b n + a := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hround : ((blockCopies a b n ⌈/⌉ b : ℕ) : ℝ) ≤ ((blockCopies a b n : ℝ) + b) / b := by
    apply (le_div_iff₀ hb').mpr
    norm_cast
    rw [Nat.ceilDiv_eq_add_pred_div]
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  rw [blockCopies, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left hround (Nat.cast_nonneg a)).trans_eq ?_
  rw [add_div, div_self hb'.ne']
  ring

private theorem blockCopies_le {a b : ℕ} (hb : 0 < b) (n : ℕ) :
    (blockCopies a b n : ℝ) ≤ (1 + (n : ℝ) * a) * (max 1 ((a : ℝ) / b)) ^ n := by
  let u := max 1 ((a : ℝ) / b)
  have hu : 1 ≤ u := le_max_left _ _
  induction n with
  | zero => simp [blockCopies]
  | succ n ih =>
    refine (blockCopies_step hb n).trans ?_
    calc
      _ ≤ u * ((1 + (n : ℝ) * a) * u ^ n) + a * u ^ (n + 1) :=
        add_le_add (mul_le_mul (le_max_right _ _) ih (Nat.cast_nonneg _) (zero_le_one.trans hu))
          (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hu))
      _ = (1 + ((n + 1 : ℕ) : ℝ) * a) * u ^ (n + 1) := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        ring

/-- Carry the extra input past the converted block, then convert it using
one comparison for each padded group of b copies. -/
private theorem convertBlocks {X Y Z : Graph} {a b : ℕ} (hb : 0 < b)
    (h : (X.strong Z).copies b ≼ (Y.strong Z).copies a) (n : ℕ) :
    ((X.power n).strong Z).copies 1 ≼ ((Y.power n).strong Z).copies (blockCopies a b n) := by
  induction n with
  | zero => exact (((X.power_zero.trans Y.power_zero.symm).strong (.refl Z)).copies 1).1
  | succ n ih =>
    let t := blockCopies a b n
    calc
      _ ≼ ((X.strong (X.power n)).strong Z).copies 1 :=
        (((X.power_succ n).strong (.refl Z)).copies 1).1
      _ ≼ ((X.strong (Y.power n)).strong Z).copies t := by
        simpa only [one_mul] using ih.carry_left X 1
      _ ≼ ((X.strong (Y.power n)).strong Z).copies (b * (t ⌈/⌉ b)) :=
        (edgeless_le_iff.mpr (padCopies hb t)).strong_mono (.refl _)
      _ ≼ ((Y.strong (Y.power n)).strong Z).copies (a * (t ⌈/⌉ b)) :=
        h.carry_right (Y.power n) (t ⌈/⌉ b)
      _ ≼ _ := (((Y.power_succ n).strong (.refl Z)).copies _).2

/-- The finite-block upper bound in Proposition 7.1, also valid for a < b. -/
theorem sideCount_le_catalyst {X Y Z : Graph} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hZ : Nonempty Z.V) (h : (X.strong Z).copies b ≼ (Y.strong Z).copies a) (n : ℕ) :
    (sideCount X Y n : ℝ) ≤ (Z.card : ℝ) * (1 + (n : ℝ) * a) * (max 1 ((a : ℝ) / b)) ^ n := by
  have hadm : Z.card * blockCopies a b n ∈ admissibleCounts X Y n := by
    refine ⟨Nat.mul_pos (Fintype.card_pos_iff.mpr hZ) (blockCopies_pos ha hb n), ?_⟩
    exact (attach (X.power n) hZ).trans ((copies_one _).2.trans
      ((convertBlocks hb h n).trans (drop_to_labels _ _ _)))
  calc
    _ ≤ ((Z.card * blockCopies a b n : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sInf_le hadm)
    _ ≤ _ := by
      rw [Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (blockCopies_le hb n) (Nat.cast_nonneg _)

end GraphSpectrum
