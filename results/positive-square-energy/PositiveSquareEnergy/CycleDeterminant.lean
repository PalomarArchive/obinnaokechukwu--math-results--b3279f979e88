module

public import PositiveSquareEnergy.CyclePermutations

@[expose] public section

/-!
# The weighted determinant of an odd cycle

In `eq:match` every transposition contributes one squared modulus after
its sign is included. The two full orientations supply the imaginary term.
-/

namespace PositiveSquareEnergy

open Equiv Finset SimpleGraph Matrix
open Complex (I)
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

/-- The two directed neighbours, including the cyclic wrap. -/
theorem cycleGraph_adj_iff_step (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ j = i + 1 ∨ j = i - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add',
    eq_sub_iff_add_eq, or_comm, eq_comm (a := i)]

theorem norm_cycleProduct (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖cycleProduct A‖ = ∏ i, ‖A i (i + 1)‖ := by
  exact Complex.norm_prod _ _

private noncomputable def cycleDetTerm (A : Matrix (Fin n) (Fin n) ℂ)
    (a : Fin n → ℝ) (σ : Perm (Fin n)) : ℂ :=
  ((Perm.sign σ : ℤ) : ℂ) * ∏ i, (diagonal (fun j => (a j : ℂ)) + I • A) (σ i) i

variable (hn : 3 ≤ n) (ho : Odd n) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
  (hz : ∀ i j, ¬ (cycleGraph n).Adj i j → A i j = 0) (a : Fin n → ℝ)

include hn hz in
private theorem cycleDetTerm_zero (σ : Perm (Fin n)) (hσ : ¬ FollowsCycle σ) :
    cycleDetTerm A a σ = 0 := by
  unfold FollowsCycle at hσ
  obtain ⟨i, hi⟩ := not_forall.mp hσ
  have hne : σ i ≠ i := fun he => hi (.inl he)
  have hnon : ¬(cycleGraph n).Adj (σ i) i :=
    fun had => hi (.inr ((cycleGraph_adj_iff_step hn _ _).mp had.symm))
  unfold cycleDetTerm
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ i)
  simp [hne, hz _ _ hnon]

include hn hA hz in
private theorem cycleDetTerm_matching (Q : Finset (Fin n)) (hQ : Q ∈ cycleMatchings n) :
    cycleDetTerm A a (cycleMatchingPerm hQ) =
      (((∏ i ∈ Q, ‖A i (i + 1)‖ ^ 2) * ∏ i ∈ cycleUncovered Q, a i : ℝ) : ℂ) := by
  let B := diagonal (fun j => (a j : ℂ)) + I • A
  let F (i : Fin n) := B (cycleMatchingPerm hQ i) i
  have hp (i : Fin n) (hi : i ∈ Q) : F i * F (i + 1) =
      (-1 : ℂ) * (‖A i (i + 1)‖ : ℂ) ^ 2 := by
    have hn' : i ≠ i + 1 := ((cycleGraph_adj_iff_step hn i _).mpr (Or.inl rfl)).ne
    have hnext := mem_cycleMatchings.mp hQ i hi
    have hs : cycleMatchingPerm hQ i = i + 1 := by simp [cycleMatchingPerm_apply, hi]
    have he : cycleMatchingPerm hQ (i + 1) = i := by
      simp [cycleMatchingPerm_apply, hi, hnext]
    unfold F B
    rw [hs, he]
    simp only [Matrix.add_apply, diagonal_apply_ne _ hn', diagonal_apply_ne _ hn'.symm,
      zero_add, Matrix.smul_apply, smul_eq_mul]
    rw [← hA.apply (i + 1) i, Complex.star_def]
    calc
      _ = I ^ 2 * (A i (i + 1) * conj (A i (i + 1))) := by ring
      _ = _ := by rw [Complex.I_sq, Complex.mul_conj']
  have hu (i : Fin n) (hi : i ∈ cycleUncovered Q) : F i = (a i : ℂ) := by
    obtain ⟨hi, hp⟩ := mem_cycleUncovered.mp hi
    have hd := hz i i (by simp)
    simp [F, B, cycleMatchingPerm_apply, hi, hp, hd]
  have hprod := prod_cycle_partition F hQ
  rw [prod_congr rfl hp, prod_mul_distrib, prod_const, prod_congr rfl hu] at hprod
  change ((Perm.sign (cycleMatchingPerm hQ) : ℤ) : ℂ) * (∏ i, F i) = _
  rw [sign_cycleMatchingPerm hn hQ, hprod]
  push_cast
  rw [← mul_assoc, ← mul_assoc, ← mul_pow]
  simp

include hn ho hA in
private theorem cycleDetTerm_forward :
    cycleDetTerm A a (finRotate n) = I ^ n * conj (cycleProduct A) := by
  rw [cycleDetTerm, (sign_cycle_rotations ho).1]
  have he (i : Fin n) :
      (diagonal (fun j => (a j : ℂ)) + I • A) (finRotate n i) i = I * conj (A i (i + 1)) := by
    have hn' : i ≠ i + 1 := ((cycleGraph_adj_iff_step hn i _).mpr (Or.inl rfl)).ne
    rw [finRotate_apply, Matrix.add_apply, Matrix.smul_apply, ← hA.apply (i + 1) i,
      Complex.star_def]
    simp [hn'.symm]
  simp_rw [he]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, cycleProduct, map_prod]
  norm_num

include hn ho in
private theorem cycleDetTerm_backward :
    cycleDetTerm A a ((finRotate n)⁻¹) = I ^ n * cycleProduct A := by
  rw [cycleDetTerm, (sign_cycle_rotations ho).2]
  let B := diagonal (fun j => (a j : ℂ)) + I • A
  have he (i : Fin n) : B ((finRotate n)⁻¹ (finRotate n i)) (finRotate n i) =
      I * A i (i + 1) := by
    have hn' : i ≠ i + 1 := ((cycleGraph_adj_iff_step hn i _).mpr (Or.inl rfl)).ne
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply, finRotate_apply]
    simp [B, hn']
  rw [← Equiv.prod_comp (finRotate n) (fun i => B ((finRotate n)⁻¹ i) i)]
  simp_rw [he]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, cycleProduct]
  norm_num

omit [NeZero n] in
private theorem odd_cycle_components (ho : Odd n) (b p : ℝ) :
    (b : ℂ) + 2 * I ^ n * p =
      (b : ℂ) + ((2 * (-1 : ℝ) ^ ((n - 1) / 2) * p : ℝ) : ℂ) * I := by
  have hn : n = 2 * ((n - 1) / 2) + 1 := by
    obtain ⟨k, hk⟩ := ho
    omega
  have hi := congrArg (fun k : ℕ => I ^ k) hn
  rw [pow_succ, pow_mul, Complex.I_sq] at hi
  rw [hi]
  push_cast
  ring

include hn ho hA hz

/-- Equation `eq:match`, with a real diagonal and any supported Hermitian weighting. -/
theorem det_cycle_eq :
    (diagonal (fun i => (a i : ℂ)) + I • A).det =
      (cycleMatchingSum (fun i => ‖A i (i + 1)‖) a : ℂ) +
        2 * I ^ n * ((cycleProduct A).re : ℂ) := by
  rw [Matrix.det_apply']
  change ∑ σ, cycleDetTerm A a σ = _
  rw [sum_cycle_perms hn (cycleDetTerm A a) _ (cycleDetTerm_zero hn A hz a)
      (cycleDetTerm_matching hn A hA hz a),
    cycleDetTerm_forward hn ho A hA a, cycleDetTerm_backward hn ho A a,
    cycleMatchingSum, Complex.ofReal_sum, add_assoc, ← mul_add, add_comm (conj _),
    Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  ring

/-- For odd length the full orientations have zero real contribution. -/
theorem det_cycle_re :
    (diagonal (fun i => (a i : ℂ)) + I • A).det.re =
      cycleMatchingSum (fun i => ‖A i (i + 1)‖) a := by
  rw [det_cycle_eq hn ho A hA hz a, odd_cycle_components ho]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

/-- The full orientation contribution has sign determined by n modulo four and Re p. -/
theorem det_cycle_im :
    (diagonal (fun i => (a i : ℂ)) + I • A).det.im =
      2 * (-1 : ℝ) ^ ((n - 1) / 2) * (cycleProduct A).re := by
  rw [det_cycle_eq hn ho A hA hz a, odd_cycle_components ho]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]

theorem det_cycle_re_pos (ha : ∀ i, 0 < a i) :
    0 < (diagonal (fun i => (a i : ℂ)) + I • A).det.re := by
  rw [det_cycle_re hn ho A hA hz a]
  exact cycleMatchingSum_pos _ a ha

end PositiveSquareEnergy
