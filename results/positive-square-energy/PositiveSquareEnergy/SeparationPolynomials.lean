module

public import PositiveSquareEnergy.PentagonElimination
public import PositiveSquareEnergy.Pentagon
public import PositiveSquareEnergy.SeparationRoots
public import PositiveSquareEnergy.BridgeDeterminant

@[expose] public section

/-!
# Characteristic polynomials of the two examples

The formulas for `eq:separate` follow from ordinary characteristic
polynomials evaluated on the positive imaginary ray. The bridge and
one-leaf calculations supply the two determinant expansions there.
-/

namespace PositiveSquareEnergy

open Polynomial SimpleGraph
open Complex (I)

/-- D₅ for the cycle on five vertices. -/
noncomputable def pentagonCharpoly : ℂ[X] := (X - 2) * (X ^ 2 + X - 1) ^ 2

/-- D₄ for the path on four vertices. -/
noncomputable def pathFourCharpoly : ℂ[X] := X ^ 4 - 3 * X ^ 2 + 1

theorem eval_charpoly_I_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) :
    (G.adjMatrix ℂ).charpoly.eval (I * (t : ℂ)) =
      I ^ Fintype.card V * graphPhaseDet G t := by
  rw [Matrix.eval_charpoly]
  have he : Matrix.scalar V (I * (t : ℂ)) - G.adjMatrix ℂ =
      I • phaseMatrix (G.adjMatrix ℂ) t := by
    have hs : Matrix.scalar V (I * (t : ℂ)) = (I * (t : ℂ)) • (1 : Matrix V V ℂ) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [hs, phaseMatrix, smul_add, smul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
      sub_eq_add_neg]
  rw [he, Matrix.det_smul, graphPhaseDet]

theorem charpoly_eq_of_graphPhaseDet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : ℂ[X])
    (h : ∀ t : ℝ, 0 < t → I ^ Fintype.card V * graphPhaseDet G t = P.eval (I * (t : ℂ))) :
    (G.adjMatrix ℂ).charpoly = P := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hi : Function.Injective (fun t : ℝ => I * (t : ℂ)) :=
    (mul_right_injective₀ Complex.I_ne_zero).comp Complex.ofReal_injective
  apply ((Set.Ioi_infinite (0 : ℝ)).image hi.injOn).mono
  rintro _ ⟨t, ht, rfl⟩
  exact (eval_charpoly_I_mul G t).trans (h t ht)

theorem charpoly_pentagon :
    ((cycleGraph 5).adjMatrix ℂ).charpoly = pentagonCharpoly := by
  apply charpoly_eq_of_graphPhaseDet
  intro t _
  rw [graphPhaseDet, det_phaseMatrix_pentagon, Fintype.card_fin]
  have hp : pentagonCharpoly = X ^ 5 - 5 * X ^ 3 + 5 * X - 2 := by
    unfold pentagonCharpoly
    ring
  have hi : I ^ 5 = I := by rw [pow_succ, Complex.I_pow_four, one_mul]
  simp only [hp, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, mul_pow,
    hi, Complex.I_pow_three]
  push_cast
  linear_combination 2 * Complex.I_sq

theorem charpoly_path_four :
    ((pathGraph 4).adjMatrix ℂ).charpoly = pathFourCharpoly := by
  apply charpoly_eq_of_graphPhaseDet
  intro t _
  rw [graphPhaseDet, det_phaseMatrix_path_four, Fintype.card_fin]
  simp only [pathFourCharpoly, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
    eval_ofNat, eval_one, mul_pow, Complex.I_pow_four, Complex.I_sq, pentagonQ]
  push_cast
  ring

theorem graphPhaseDet_jStar {t : ℝ} (ht : 0 < t) :
    graphPhaseDet jStar t = graphPhaseDet (cycleGraph 5) t ^ 2 + (pentagonQ t : ℂ) ^ 2 := by
  rw [graphPhaseDet, adjMatrix_eq_joinedMatrix jStar (cycleGraph 5) 0 (cycleGraph 5) 0
    jStar_adj_left jStar_adj_right jStar_adj_cross, det_phaseMatrix_bridge _ _ _
    ((cycleGraph 5).isHermitian_adjMatrix ℂ) _ ht, det_phaseMatrix_erase_pentagon,
    det_phaseMatrix_path_four, graphPhaseDet, pow_two, pow_two]

theorem charpoly_jStar :
    (jStar.adjMatrix ℂ).charpoly = pentagonCharpoly ^ 2 - pathFourCharpoly ^ 2 := by
  apply charpoly_eq_of_graphPhaseDet
  intro t ht
  rw [jStar_card_vertices, graphPhaseDet_jStar ht, eval_sub, eval_pow, eval_pow,
    ← charpoly_pentagon, ← charpoly_path_four, eval_charpoly_I_mul, eval_charpoly_I_mul,
    Fintype.card_fin, Fintype.card_fin]
  have hq : graphPhaseDet (pathGraph 4) t = (pentagonQ t : ℂ) :=
    det_phaseMatrix_path_four t
  have hi : I ^ 10 = -1 := by rw [Complex.I_pow_eq_pow_mod]; exact Complex.I_sq
  have hj : I ^ 5 = I := by rw [pow_succ, Complex.I_pow_four, one_mul]
  rw [hq, hi, hj, Complex.I_pow_four, mul_pow, Complex.I_sq]
  ring

theorem charpoly_pentagonLeaves_one :
    ((pentagonLeaves 1).adjMatrix ℂ).charpoly =
      pentagonCharpoly * ((X ^ 2 - 1) * pentagonCharpoly - 2 * X * pathFourCharpoly) := by
  apply charpoly_eq_of_graphPhaseDet
  intro t ht
  rw [pentagonLeaves_card_vertices, graphPhaseDet_pentagonLeaves _ ht]
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat, ← charpoly_pentagon,
    ← charpoly_path_four, eval_charpoly_I_mul, Fintype.card_fin]
  have hq : graphPhaseDet (pathGraph 4) t = (pentagonQ t : ℂ) :=
    det_phaseMatrix_path_four t
  have hi : I ^ (11 + 1) = 1 := by rw [Complex.I_pow_eq_pow_mod]; exact pow_zero _
  have hj : I ^ 5 = I := by rw [pow_succ, Complex.I_pow_four, one_mul]
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [hq, hi, hj, Complex.I_pow_four, mul_pow, Complex.I_sq, Nat.cast_one]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem charpoly_jStar_factored :
    (jStar.adjMatrix ℂ).charpoly =
      -((X - 1) * (X ^ 2 - X - 3) * (X ^ 2 + X - 1) ^ 2 * separationCubic (-X)) := by
  rw [charpoly_jStar]
  unfold pentagonCharpoly pathFourCharpoly separationCubic
  ring

theorem charpoly_pentagonLeaves_one_factored :
    ((pentagonLeaves 1).adjMatrix ℂ).charpoly =
      -((X - 2) * (X ^ 2 + X - 1) ^ 3 * separationQuintic (-X)) := by
  rw [charpoly_pentagonLeaves_one]
  unfold pentagonCharpoly pathFourCharpoly separationQuintic
  ring

end PositiveSquareEnergy
