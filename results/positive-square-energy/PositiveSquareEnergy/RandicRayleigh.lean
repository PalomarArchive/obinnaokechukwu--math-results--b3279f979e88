module

public import PositiveSquareEnergy.EdgeSums
public import PositiveSquareEnergy.Randic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

/-! # Rayleigh bounds for adjacency and the Randić index

The complex and real forms use the actual adjacency spectrum. The degree
square roots supply the first inequality in the Randić comparison.
-/

namespace PositiveSquareEnergy

open scoped ComplexOrder

open SimpleGraph Finset Matrix Unitary

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem hermitian_rayleigh (A : Matrix V V ℂ) (hA : A.IsHermitian)
    {r : ℝ} (hr : ∀ i, hA.eigenvalues i ≤ r) (x : V → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).re ≤ r * ∑ i, ‖x i‖ ^ 2 := by
  have hd : ((r : ℂ) • (1 : Matrix V V ℂ) -
      diagonal (RCLike.ofReal ∘ hA.eigenvalues)).PosSemidef := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    simpa [sub_nonneg] using hr i
  have hp : ((r : ℂ) • (1 : Matrix V V ℂ) - A).PosSemidef := by
    have hc := hd.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix V V ℂ)
    change (conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      ((r : ℂ) • (1 : Matrix V V ℂ) - diagonal (RCLike.ofReal ∘ hA.eigenvalues))).PosSemidef at hc
    rw [map_sub, map_smul, map_one, ← hA.spectral_theorem] at hc
    exact hc
  have h := hp.re_dotProduct_nonneg x
  change 0 ≤ (star x ⬝ᵥ (((r : ℂ) • (1 : Matrix V V ℂ) - A) *ᵥ x)).re at h
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg] at h
  have hx : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    exact sum_congr rfl fun i _ => by
      rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj']
      simp [← Complex.ofReal_pow]
  rwa [hx] at h

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The largest adjacency eigenvalue, with value zero on the empty graph. -/
noncomputable def largestAdjEigenvalue : ℝ := ⨆ i, (G.isHermitian_adjMatrix ℂ).eigenvalues i

theorem adjEigenvalue_le_largest (i : V) :
    (G.isHermitian_adjMatrix ℂ).eigenvalues i ≤ largestAdjEigenvalue G := by
  exact le_ciSup (Set.finite_range _).bddAbove i

theorem exists_adjEigenvalue_eq_largest [Nonempty V] :
    ∃ i, (G.isHermitian_adjMatrix ℂ).eigenvalues i = largestAdjEigenvalue G := by
  exact exists_eq_ciSup_of_finite

theorem largestAdjEigenvalue_eq_zero_of_card_edges_eq_zero (hm : G.edgeFinset.card = 0) :
    largestAdjEigenvalue G = 0 := by
  cases isEmpty_or_nonempty V with
  | inl _ =>
    rw [largestAdjEigenvalue, iSup, Set.range_eq_empty, Real.sSup_empty]
  | inr _ =>
    obtain ⟨i, hi⟩ := exists_adjEigenvalue_eq_largest G
    have he := edgeFinset_eq_empty.mp (card_eq_zero.mp hm)
    have hz : G.adjMatrix ℂ = 0 := by
      ext u v
      rw [adjMatrix_apply, ite_eq_right (show ¬ G.Adj u v by rw [he]; simp)]
      rfl
    have hzv (x : V → ℂ) : (G.adjMatrix ℂ) *ᵥ x = 0 := by rw [hz, zero_mulVec]
    rw [← hi, (G.isHermitian_adjMatrix ℂ).eigenvalues_eq, hzv, dotProduct_zero]
    simp

theorem adjacency_rayleigh (x : V → ℂ) :
    (star x ⬝ᵥ ((G.adjMatrix ℂ) *ᵥ x)).re ≤ largestAdjEigenvalue G * ∑ i, ‖x i‖ ^ 2 := by
  exact hermitian_rayleigh _ (G.isHermitian_adjMatrix ℂ) (adjEigenvalue_le_largest G) x

theorem adjacency_rayleigh_real (x : V → ℝ) :
    (∑ u, ∑ v, if G.Adj u v then x u * x v else 0) ≤
      largestAdjEigenvalue G * ∑ i, x i ^ 2 := by
  have h := adjacency_rayleigh G fun i => (x i : ℂ)
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have he : (star (fun i => (x i : ℂ)) ⬝ᵥ ((G.adjMatrix ℂ) *ᵥ fun i => (x i : ℂ))).re =
      ∑ u, ∑ v, if G.Adj u v then x u * x v else 0 := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, mul_sum, Complex.re_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases ha : G.Adj u v <;> simp [adjMatrix_apply, ha]
  rwa [he] at h

theorem sum_edgeDegreeRoot_le_card_mul_largest :
    (∑ e ∈ G.edgeFinset, edgeDegreeRoot G e) ≤
      (G.edgeFinset.card : ℝ) * largestAdjEigenvalue G := by
  let x (i : V) := Real.sqrt (G.degree i : ℝ)
  have h := adjacency_rayleigh_real G x
  have hsum : (∑ i, x i ^ 2) = 2 * (G.edgeFinset.card : ℝ) := by
    simp only [x, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hw : (∑ u, ∑ v, if G.Adj u v then x u * x v else 0) =
      2 * ∑ e ∈ G.edgeFinset, edgeDegreeRoot G e := by
    rw [sum_adj_eq_twice_sum_edges G (fun u v => x u * x v) (fun _ _ => mul_comm _ _)]
    congr 1
    refine sum_congr rfl fun e _ => ?_
    obtain ⟨u, v⟩ := e
    rw [edgeDegreeRoot_mk, Real.sqrt_mul (by positivity)]
    rfl
  rw [hsum, hw] at h
  linarith

theorem randic_rayleigh (hm : 0 < G.edgeFinset.card) :
    (G.edgeFinset.card : ℝ) ^ 2 / randicIndex G ≤ (∑ e ∈ G.edgeFinset, edgeDegreeRoot G e) ∧
    (∑ e ∈ G.edgeFinset, edgeDegreeRoot G e) ≤
      (G.edgeFinset.card : ℝ) * largestAdjEigenvalue G := by
  exact ⟨card_edges_sq_div_randicIndex_le_sum G hm, sum_edgeDegreeRoot_le_card_mul_largest G⟩

theorem largestAdjEigenvalue_pos (hm : 0 < G.edgeFinset.card) :
    0 < largestAdjEigenvalue G := by
  have hp := (sum_edgeDegreeRoot_pos G hm).trans_le (sum_edgeDegreeRoot_le_card_mul_largest G)
  exact pos_of_mul_pos_right hp (Nat.cast_nonneg _)

theorem card_edges_le_randicIndex_mul_largest (hm : 0 < G.edgeFinset.card) :
    (G.edgeFinset.card : ℝ) ≤ randicIndex G * largestAdjEigenvalue G := by
  obtain ⟨h₁, h₂⟩ := randic_rayleigh G hm
  have h := (div_le_iff₀ (randicIndex_pos G hm)).mp (h₁.trans h₂)
  rw [pow_two, mul_assoc, mul_comm (largestAdjEigenvalue G)] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr hm)

theorem largestAdjEigenvalue_le_sqrt_energy (hm : 0 < G.edgeFinset.card) :
    largestAdjEigenvalue G ≤ Real.sqrt (graphPositiveEnergy G) := by
  obtain ⟨⟨u, v⟩, _⟩ := card_pos.mp hm
  have : Nonempty V := ⟨u⟩
  obtain ⟨i, hi⟩ := exists_adjEigenvalue_eq_largest G
  have hp := largestAdjEigenvalue_pos G hm
  have hs : largestAdjEigenvalue G ^ 2 ≤ graphPositiveEnergy G := by
    unfold graphPositiveEnergy positiveEnergy
    have hn (j : V) (_ : j ∈ univ) :
        0 ≤ if 0 < (G.isHermitian_adjMatrix ℂ).eigenvalues j then
          (G.isHermitian_adjMatrix ℂ).eigenvalues j ^ 2 else 0 := by
      split <;> positivity
    simpa only [hi, ite_eq_left hp] using single_le_sum hn (mem_univ i)
  exact (Real.le_sqrt hp.le ((sq_nonneg _).trans hs)).mpr hs

end PositiveSquareEnergy
