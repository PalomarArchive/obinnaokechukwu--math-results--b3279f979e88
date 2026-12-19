module

public import GraphSpectrum.Capacity
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The handle formulation of the Lovász number (§6.1)

A certificate uses real Euclidean coordinates in an arbitrary finite dimension.
The overlap bound need not be constant. Only for the odd-cycle specialization
do we use one Fourier coordinate as the handle.
-/
noncomputable section
open Finset

namespace GraphSpectrum

def Graph.handleBounds (G : Graph) : Set ℝ :=
  {t | 0 < t ∧ ∃ (I : Type) (_ : Fintype I) (u : G.V → I → ℝ) (h : I → ℝ),
    (∑ i, h i * h i = 1) ∧ (∀ x, ∑ i, u x i * u x i = 1) ∧
    (∀ x y, ¬ G.conf x y → ∑ i, u x i * u y i = 0) ∧
    ∀ x, 1 / t ≤ (∑ i, h i * u x i) ^ 2}

def Graph.theta (G : Graph) : ℝ := sInf G.handleBounds

private theorem bessel {I : Type} [Fintype I] {m : ℕ}
    (v : Fin m → I → ℝ) (h : I → ℝ) (hh : ∑ i, h i * h i = 1)
    (hv : ∀ x y, ∑ i, v x i * v y i = if x = y then 1 else 0) :
    ∑ x, (∑ i, h i * v x i) ^ 2 ≤ 1 := by
  let p (x : Fin m) := ∑ i, h i * v x i
  let q (i : I) := ∑ x, p x * v x i
  have proj (w : I → ℝ) :
      ∑ i, w i * q i = ∑ x, p x * ∑ i, w i * v x i := by
    simp only [q, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hq : ∑ i, h i * q i = ∑ x, p x ^ 2 := by
    simpa only [p, sq] using proj h
  have hqq : ∑ i, q i * q i = ∑ x, p x ^ 2 := by
    rw [proj]
    refine sum_congr rfl fun x _ => ?_
    have he : ∑ i, q i * v x i = p x := by
      have hh' := proj (v x)
      rw [show (∑ i, v x i * q i) = ∑ i, q i * v x i from
        sum_congr rfl fun i _ => mul_comm _ _] at hh'
      simpa [hv] using hh'
    rw [he, sq]
  have hr : 0 ≤ ∑ i, (h i * h i - 2 * (h i * q i) + q i * q i) := by
    refine sum_nonneg fun i _ => ?_
    nlinarith only [sq_nonneg (h i - q i)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hh, hq, hqq] at hr
  change ∑ x, p x ^ 2 ≤ 1
  linarith only [hr]

/-- Reserve one extra coordinate to give a unit handle even on the empty graph. -/
theorem handle_nonempty (G : Graph) : G.handleBounds.Nonempty := by
  classical
  let t : ℝ := Fintype.card (Option G.V)
  have ht : 0 < t := Nat.cast_pos.mpr Fintype.card_pos
  let u (x : G.V) (i : Option G.V) : ℝ := if i = some x then 1 else 0
  let h (_ : Option G.V) := Real.sqrt (1/t)
  refine ⟨t, ht, Option G.V, inferInstance, u, h, ?_, ?_, ?_, ?_⟩
  · have hs (i : Option G.V) : h i * h i = 1 / t := by
      exact Real.mul_self_sqrt (by positivity)
    simp only [hs, sum_const, card_univ, nsmul_eq_mul]
    change t * (1 / t) = 1
    field_simp
  · intro x
    simp [u]
  · intro x y hxy
    have ne : x ≠ y := fun e => hxy (.inl e)
    simp [u, Ne.symm ne]
  · intro x
    simp [h, u, Real.sq_sqrt ht.le]

/-- Tensor the handle and the letters of each word. Independence gives
a zero factor in every off-diagonal inner product. -/
theorem handle_power {G : Graph} {t : ℝ} (ht : t ∈ G.handleBounds) (n : ℕ) :
    ((G.power n).alpha : ℝ) ≤ t ^ n := by
  classical
  obtain ⟨ht,I,fi,u,h,hh,hd,hz,hu⟩ := ht
  obtain ⟨f,hf⟩ := (G.power n).edgeless_alpha_le
  let H (i : Fin n → I) := ∏ j, h (i j)
  let v (x : Fin (G.power n).alpha) (i : Fin n → I) := ∏ j, u (f x j) (i j)
  have hH : ∑ i, H i * H i = 1 := by
    simp only [H, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => I) (fun _ i => h i * h i)]
    simp [hh]
  have hv (x y) : ∑ i, v x i * v y i = if x = y then 1 else 0 := by
    simp only [v, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => I)
      (fun j i => u (f x j) i * u (f y j) i)]
    split
    · rename_i e
      subst y
      simp [hd]
    · rename_i e
      have hxy : ¬ (G.power n).conf (f x) (f y) :=
        fun a => e ((Graph.conf_edgeless x y).mp (hf x y a))
      obtain ⟨j,hj⟩ := not_forall.mp (mt (Graph.conf_power (G := G) _ _).mpr hxy)
      exact prod_eq_zero (mem_univ j) (hz _ _ hj)
  have lower (x) : (1 / t) ^ n ≤ (∑ i, H i * v x i) ^ 2 := by
    simp only [H, v, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => I)
      (fun j i => h i * u (f x j) i), ← prod_pow]
    have hle := prod_le_prod₀ (s := univ) (f := fun _ : Fin n => 1 / t)
      (g := fun j => (∑ i, h i * u (f x j) i) ^ 2)
      (fun _ _ => by positivity) (fun _ _ => hu _)
    simpa only [prod_const, card_univ, Fintype.card_fin] using hle
  have hc := (sum_le_sum (s := univ) (fun x _ => lower x)).trans (bessel v H hH hv)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow,
    ← mul_div_assoc, mul_one, div_le_iff₀ (pow_pos ht n), one_mul] at hc
  exact hc

theorem capacity_le_theta (G : Graph) : G.capacity ≤ G.theta := by
  apply le_csInf (handle_nonempty G)
  intro t ht
  exact Graph.capacity_le_of_powers ht.1.le (fun n _ => handle_power ht n)

end GraphSpectrum
