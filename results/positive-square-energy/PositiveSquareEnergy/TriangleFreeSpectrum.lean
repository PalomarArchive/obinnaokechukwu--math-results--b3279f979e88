module

public import PositiveSquareEnergy.RandicRayleigh
public import PositiveSquareEnergy.Spectral
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

/-!
# Triangle-free spectra and the Randić comparison

Absolute values in the adjacency Rayleigh form bound every eigenvalue
in modulus. A zero third moment then bounds the negative energy below,
including for graphs with isolated vertices.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset Matrix Unitary

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Rayleigh estimate on the vector of coordinate norms. -/
theorem adjacency_abs_rayleigh (x : V → ℂ) :
    (∑ i, ‖x i‖ * ‖((G.adjMatrix ℂ) *ᵥ x) i‖) ≤
      largestAdjEigenvalue G * ∑ i, ‖x i‖ ^ 2 := by
  refine le_trans ?_ (adjacency_rayleigh_real G (fun i => ‖x i‖))
  refine sum_le_sum fun i _ => ?_
  change ‖x i‖ * ‖∑ j, G.adjMatrix ℂ i j * x j‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg (x i))).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases h : G.Adj i j <;> simp [h]

theorem abs_adjEigenvalue_le_largest (i : V) :
    |(G.isHermitian_adjMatrix ℂ).eigenvalues i| ≤ largestAdjEigenvalue G := by
  let y := (G.isHermitian_adjMatrix ℂ).eigenvectorBasis i
  have hnorm : (∑ j, ‖y j‖ ^ 2) = 1 := by
    rw [← EuclideanSpace.norm_sq_eq]
    exact (congrArg (· ^ 2) ((G.isHermitian_adjMatrix ℂ).eigenvectorBasis.orthonormal.norm_eq_one i)).trans
      (one_pow _)
  have hr := adjacency_abs_rayleigh G y
  rw [(G.isHermitian_adjMatrix ℂ).mulVec_eigenvectorBasis i, hnorm, mul_one] at hr
  refine le_trans (le_of_eq ?_) hr
  conv_lhs => rw [← mul_one |(G.isHermitian_adjMatrix ℂ).eigenvalues i|, ← hnorm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  ring

theorem trace_cube_eq_zero_of_triangleFree (hf : G.CliqueFree 3) :
    ((G.adjMatrix ℂ) ^ 3).trace = 0 := by
  rw [pow_succ, pow_two, Matrix.trace]
  refine sum_eq_zero fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  refine sum_eq_zero fun k _ => ?_
  by_cases hik : G.Adj i k
  · by_cases hkj : G.Adj k j
    · have hji : ¬G.Adj j i := fun h => hf _ (is3Clique_triple_iff.mpr ⟨hik, h.symm, hkj⟩)
      simp [hji]
    simp [hkj]
  simp [hik]

theorem sum_cube_eq_zero_of_triangleFree (hf : G.CliqueFree 3) :
    ∑ i, (G.isHermitian_adjMatrix ℂ).eigenvalues i ^ 3 = 0 := by
  have htrace : ((G.adjMatrix ℂ) ^ 3).trace.re =
      ∑ i, (G.isHermitian_adjMatrix ℂ).eigenvalues i ^ 3 := by
    conv_lhs =>
      rw [(G.isHermitian_adjMatrix ℂ).spectral_theorem, ← map_pow, conjStarAlgAut_apply, trace_mul_cycle,
        coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
    simp [← Complex.ofReal_pow]
  rw [← htrace, trace_cube_eq_zero_of_triangleFree G hf, Complex.zero_re]

/-- The positive and negative absolute cubic sums coincide and give both bounds in the proof. -/
theorem triangleFree_cube_bounds (hf : G.CliqueFree 3) (hm : 0 < G.edgeFinset.card) :
    let d := (G.isHermitian_adjMatrix ℂ).eigenvalues
    let ρ := largestAdjEigenvalue G
    ρ ^ 3 ≤ (∑ i, if 0 < d i then d i ^ 3 else 0) ∧
      (∑ i, if 0 < d i then d i ^ 3 else 0) = (∑ i, if d i < 0 then |d i| ^ 3 else 0) ∧
      (∑ i, if d i < 0 then |d i| ^ 3 else 0) ≤ ρ * graphNegativeEnergy G := by
  intro d ρ
  obtain ⟨⟨u, _⟩, _⟩ := card_pos.mp hm
  have : Nonempty V := ⟨u⟩
  have hp : 0 < ρ := largestAdjEigenvalue_pos G hm
  obtain ⟨k, hk⟩ := exists_adjEigenvalue_eq_largest G
  change d k = ρ at hk
  refine ⟨?_, ?_, ?_⟩
  · have hn (i : V) (_ : i ∈ univ) : 0 ≤ if 0 < d i then d i ^ 3 else 0 := by
      split <;> positivity
    simpa only [hk, ite_eq_left hp] using single_le_sum hn (mem_univ k)
  · rw [← sub_eq_zero, ← sum_sub_distrib]
    refine Eq.trans ?_ (sum_cube_eq_zero_of_triangleFree G hf)
    refine sum_congr rfl fun i _ => ?_
    change _ = d i ^ 3
    rcases lt_trichotomy (d i) 0 with h | h | h
    · simp [h, h.not_gt, abs_of_neg h]
      ring
    · simp [h]
    · simp [h, h.not_gt]
  · change _ ≤ ρ * ∑ i, if d i < 0 then d i ^ 2 else 0
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : d i < 0
    · rw [ite_eq_left hi, ite_eq_left hi, pow_succ', sq_abs]
      exact mul_le_mul_of_nonneg_right (abs_adjEigenvalue_le_largest G i) (sq_nonneg _)
    simp [hi]

theorem largest_sq_le_negativeEnergy_of_triangleFree (hf : G.CliqueFree 3)
    (hm : 0 < G.edgeFinset.card) :
    largestAdjEigenvalue G ^ 2 ≤ graphNegativeEnergy G := by
  obtain ⟨h₁, h₂, h₃⟩ := triangleFree_cube_bounds G hf hm
  have h := (h₁.trans_eq h₂).trans h₃
  rw [pow_succ'] at h
  exact le_of_mul_le_mul_left h (largestAdjEigenvalue_pos G hm)

/-- The correction term retains the information needed to characterize equality. -/
theorem triangleFree_energy_bound (hf : G.CliqueFree 3) (hm : 0 < G.edgeFinset.card) :
    largestAdjEigenvalue G ^ 2 * graphPositiveEnergy G ≤
      (G.edgeFinset.card : ℝ) ^ 2 - ((G.edgeFinset.card : ℝ) - largestAdjEigenvalue G ^ 2) ^ 2 := by
  have hn := largest_sq_le_negativeEnergy_of_triangleFree G hf hm
  have hp : graphPositiveEnergy G ≤ 2 * (G.edgeFinset.card : ℝ) - largestAdjEigenvalue G ^ 2 := by
    linarith only [graph_energy_sum G, hn]
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (largestAdjEigenvalue G))]

theorem triangleFree_sqrt_le (hf : G.CliqueFree 3) (hm : 0 < G.edgeFinset.card) :
    Real.sqrt (graphPositiveEnergy G) ≤ (G.edgeFinset.card : ℝ) / largestAdjEigenvalue G ∧
    (G.edgeFinset.card : ℝ) / largestAdjEigenvalue G ≤ randicIndex G := by
  have hp := largestAdjEigenvalue_pos G hm
  constructor
  · apply (Real.sqrt_le_iff).mpr
    refine ⟨div_nonneg (Nat.cast_nonneg _) hp.le, ?_⟩
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hp), mul_comm]
    exact (triangleFree_energy_bound G hf hm).trans (sub_le_self _ (sq_nonneg _))
  · exact (div_le_iff₀ hp).mpr (card_edges_le_randicIndex_mul_largest G hm)

end PositiveSquareEnergy
