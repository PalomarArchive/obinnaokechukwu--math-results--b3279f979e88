module

public import GraphSpectrum.Codes
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# A tensor bound for independent words

For the constant-overlap case of the Lovász argument in §6.1, a weighted
sum of squares gives Bessel's bound directly in coordinates.
-/

open Finset
namespace GraphSpectrum.Cycles

private theorem bessel_bound {I : Type} [Fintype I] {m : ℕ}
    (v : Fin m → I → ℝ) (w : I → ℝ) (o : I) (a : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ho : 0 < w o) (ha : 0 ≤ a) (hv : ∀ x, v x o = 1)
    (hg : ∀ x y, ∑ i, w i * v x i * v y i = if x = y then a else 0) :
    (m : ℝ) ≤ a / w o := by
  have energy : ∑ i, w i * (∑ x, v x i) ^ 2 = m * a := by
    calc
      _ = ∑ x, ∑ y, ∑ i, w i * v x i * v y i := by
        simp_rw [sq, sum_mul_sum, mul_sum, ← mul_assoc]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by simp [hg]
  have lower : w o * (m : ℝ) ^ 2 ≤ m * a := by
    have h := single_le_sum (f := fun i => w i * (∑ x, v x i) ^ 2)
      (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (mem_univ o)
    rw [energy] at h
    simpa [hv] using h
  rcases (Nat.cast_nonneg (α := ℝ) m).eq_or_lt with h0 | hm
  · rw [← h0]
    exact div_nonneg ha ho.le
  · rw [le_div_iff₀' ho]
    apply le_of_mul_le_mul_right _ hm
    rw [mul_assoc, ← sq, mul_comm a]
    exact lower

/-- A coordinate of value one and positive weight gives a bound for every
strong power when distinguishable letters are orthogonal and all vectors
have the same weighted squared norm. -/
theorem tensor_bound {G : Graph} {I : Type} [Fintype I]
    (u : G.V → I → ℝ) (w : I → ℝ) (o : I) (a : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ho : 0 < w o) (ha : 0 ≤ a) (hu : ∀ x, u x o = 1)
    (hd : ∀ x, ∑ i, w i * u x i * u x i = a)
    (hz : ∀ x y, ¬ G.conf x y → ∑ i, w i * u x i * u y i = 0)
    (n : ℕ) : ((G.power n).alpha : ℝ) ≤ (a / w o) ^ n := by
  classical
  obtain ⟨f, hf⟩ := (G.power n).edgeless_alpha_le
  let W (i : Fin n → I) := ∏ j, w (i j)
  have hW : W (fun _ => o) = w o ^ n := by simp [W]
  rw [div_pow, ← hW]
  refine bessel_bound (fun x i => ∏ j, u (f x j) (i j)) W (fun _ => o) (a ^ n)
    ?_ ?_ (pow_nonneg ha n) ?_ ?_
  · exact fun i => prod_nonneg fun j _ => hw (i j)
  · rw [hW]
    exact pow_pos ho n
  · intro x
    simp [hu]
  · intro x y
    simp only [W, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => I)
      (fun j i => w i * u (f x j) i * u (f y j) i)]
    split
    · rename_i hxy
      subst y
      simp [hd]
    · rename_i hxy
      have h : ¬ (G.power n).conf (f x) (f y) :=
        fun hconf => hxy ((Graph.conf_edgeless x y).mp (hf x y hconf))
      obtain ⟨j, hj⟩ := not_forall.mp (mt (Graph.conf_power (G := G) _ _).mpr h)
      exact prod_eq_zero (mem_univ j) (hz _ _ hj)

end GraphSpectrum.Cycles
