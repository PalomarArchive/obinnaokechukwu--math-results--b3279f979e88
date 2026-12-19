module

public import PositiveSquareEnergy.CycleMatchings
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-!
# The cycle scale and rotation average

The rotation sum runs over all n shifts, including repetitions of a matching.
After taking the product over these shifts, each start contributes every
squared edge modulus exactly once.
-/

namespace PositiveSquareEnergy

open Finset

variable {n : ℕ} [NeZero n]

/-- The geometric mean g of the forward edge moduli in `lem:cycle`. -/
noncomputable def cycleScale (w : Fin n → ℝ) : ℝ :=
  (∏ i, w i) ^ ((n : ℝ)⁻¹)

theorem cycleScale_pow (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    cycleScale w ^ n = ∏ i, w i :=
  Real.rpow_inv_natCast_pow (prod_nonneg fun i _ => hw i) (NeZero.ne n)

theorem one_le_cycleScale (w : Fin n → ℝ) (hw : ∀ i, 1 ≤ w i) :
    1 ≤ cycleScale w := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos n)
  exact Real.one_le_rpow (one_le_prod₀ fun i _ => hw i) (inv_nonneg.mpr hn.le)

private theorem mean_ge_of_pow (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) {b : ℝ}
    (hb : 0 ≤ b) (he : b ^ n = ∏ i, z i) : b ≤ (∑ i, z i) / (n : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos n)
  have h := Real.geom_mean_le_arith_mean univ (fun _ => 1) z
    (fun _ _ => zero_le_one) (by simpa using hn) (fun i _ => hz i)
  simpa only [Real.rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← he, Real.pow_rpow_inv_natCast hb (NeZero.ne n)] using h

/-- The arithmetic–geometric mean estimate for the sum of squared edge moduli. -/
theorem cycle_mass_ge (w : Fin n → ℝ) {g : ℝ} (hprod : g ^ n = ∏ i, w i) :
    (n : ℝ) * g ^ 2 ≤ ∑ i, w i ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos n)
  rw [mul_comm, ← le_div_iff₀ hn]
  refine mean_ge_of_pow _ (fun _ => sq_nonneg _) (sq_nonneg g) ?_
  rw [prod_pow, ← hprod, pow_right_comm]

/-- The geometric scale, product identity and mass bound for every admissible weight family. -/
theorem exists_cycle_scale (w : Fin n → ℝ) (hw : ∀ i, 1 ≤ w i) :
    ∃ g : ℝ, 1 ≤ g ∧ g ^ n = (∏ i, w i) ∧ (n : ℝ) * g ^ 2 ≤ ∑ i, w i ^ 2 := by
  have hp := cycleScale_pow w (fun i => zero_le_one.trans (hw i))
  exact ⟨cycleScale w, one_le_cycleScale w hw, hp, cycle_mass_ge w hp⟩

private theorem prod_rotations (w : Fin n → ℝ) {g : ℝ} (hprod : g ^ n = ∏ i, w i)
    (Q : Finset (Fin n)) :
    (g ^ (2 * Q.card)) ^ n = ∏ r : Fin n, ∏ i ∈ Q, w (i + r) ^ 2 := by
  rw [Finset.prod_comm, pow_right_comm, pow_mul, hprod, ← prod_const]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_pow]
  exact congrArg (fun z : ℝ => z ^ 2) (Equiv.prod_comp (Equiv.addLeft i) w).symm

/-- The rotation average of one matching, with every shift counted once. -/
theorem cycleMatching_rotation_mean (w : Fin n → ℝ) {g t : ℝ} (hg : 0 < g)
    (hprod : g ^ n = ∏ i, w i) (ht : 0 < t) {Q : Finset (Fin n)} (hQ : Q ∈ cycleMatchings n) :
    g ^ n * (t / g) ^ (n - 2 * Q.card) ≤
      (∑ r : Fin n, t ^ (n - 2 * Q.card) * ∏ i ∈ Q, w (i + r) ^ 2) / (n : ℝ) := by
  have h := mean_ge_of_pow (fun r : Fin n => ∏ i ∈ Q, w (i + r) ^ 2)
    (fun _ => prod_nonneg fun _ _ => sq_nonneg _) (by positivity) (prod_rotations w hprod Q)
  have he : g ^ n = g ^ (n - 2 * Q.card) * g ^ (2 * Q.card) := by
    rw [← pow_add, ← card_cycleUncovered hQ, card_cycleUncovered_add hQ]
  rw [← mul_sum, mul_div_assoc, he, div_pow, mul_right_comm, mul_div_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private def rotate (Q : Finset (Fin n)) (r : Fin n) :=
  Q.map (Equiv.addRight r).toEmbedding

private theorem mem_rotate {Q : Finset (Fin n)} {r i : Fin n} :
    i ∈ rotate Q r ↔ i - r ∈ Q := by
  simp [rotate, mem_map_equiv, sub_eq_add_neg]

private theorem rotate_mem {Q : Finset (Fin n)} (hQ : Q ∈ cycleMatchings n) (r : Fin n) :
    rotate Q r ∈ cycleMatchings n := by
  rw [mem_cycleMatchings]
  intro i hi hj
  rw [mem_rotate, show i + 1 - r = i - r + 1 by abel] at hj
  exact mem_cycleMatchings.mp hQ _ (mem_rotate.mp hi) hj

private theorem sum_rotate (F : Finset (Fin n) → ℝ) (r : Fin n) :
    ∑ Q ∈ cycleMatchings n, F (rotate Q r) = ∑ Q ∈ cycleMatchings n, F Q := by
  refine sum_bij' (fun Q _ => rotate Q r) (fun Q _ => rotate Q (-r))
    (fun _ hQ => rotate_mem hQ _) (fun _ hQ => rotate_mem hQ _) ?_ ?_ (fun _ _ => rfl)
  · intro Q _
    ext i
    simp [mem_rotate]
  · intro Q _
    ext i
    simp [mem_rotate]

private theorem constant_matching_sum (w : Fin n → ℝ) (t : ℝ) :
    cycleMatchingSum w (fun _ => t) =
      ∑ Q ∈ cycleMatchings n, t ^ (n - 2 * Q.card) * ∏ i ∈ Q, w i ^ 2 := by
  refine sum_congr rfl fun Q hQ => ?_
  rw [prod_const, card_cycleUncovered hQ, mul_comm]

/-- The scaled unit matching sum lower bound in the proof of `lem:cycle`. -/
theorem cycleMatchingSum_ge_scaled (w a : Fin n → ℝ) {g t : ℝ} (hg : 0 < g)
    (hprod : g ^ n = ∏ i, w i) (ht : 0 < t) (ha : ∀ i, t ≤ a i) :
    g ^ n * cycleMatchingSum (fun _ : Fin n => 1) (fun _ => t / g) ≤
      cycleMatchingSum w a := by
  have hd : cycleMatchingSum w (fun _ => t) ≤ cycleMatchingSum w a := by
    refine sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left ?_
      (prod_nonneg fun i _ => sq_nonneg (w i))
    exact prod_le_prod₀ (fun _ _ => ht.le) (fun i _ => ha i)
  refine le_trans ?_ hd
  rw [constant_matching_sum, constant_matching_sum, mul_sum]
  let F (Q : Finset (Fin n)) := t ^ (n - 2 * Q.card) * ∏ i ∈ Q, w i ^ 2
  calc
    _ ≤ ∑ Q ∈ cycleMatchings n, (∑ r : Fin n, F (rotate Q r)) / (n : ℝ) := by
      refine sum_le_sum fun Q hQ => ?_
      simpa [F, rotate, prod_map] using cycleMatching_rotation_mean w hg hprod ht hQ
    _ = ∑ Q ∈ cycleMatchings n, F Q := by
      rw [← sum_div, sum_comm]
      simp_rw [sum_rotate]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n)]

end PositiveSquareEnergy
