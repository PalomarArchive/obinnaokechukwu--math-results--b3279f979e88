module

public import PositiveSquareEnergy.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Fourier modes and positive square energy of the pentagon

For the ordinary five-cycle the Fourier columns form a Vandermonde basis.
The spectrum in the proof of `lem:cycle` follows as an equality of multisets.
-/

namespace PositiveSquareEnergy

open SimpleGraph Matrix
open Complex (I)

/-- The Fourier vector of frequency j on the five-cycle. -/
noncomputable def pentagonVector (j r : Fin 5) : ℂ :=
  Complex.exp (2 * Real.pi * I * j.val * r.val / 5)

private noncomputable def fifthRoot : ℂ := Complex.exp (2 * Real.pi * I / 5)

private theorem fifthRoot_primitive : IsPrimitiveRoot fifthRoot 5 := by
  simpa [fifthRoot] using Complex.isPrimitiveRoot_exp 5 (by decide)

private theorem pentagonVector_pow (j r : Fin 5) :
    pentagonVector j r = (fifthRoot ^ j.val) ^ r.val := by
  rw [pentagonVector, fifthRoot, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Each nonzero Fourier vector realizes its cosine eigenvalue. -/
theorem pentagon_eigenvector (j : Fin 5) :
    pentagonVector j ≠ 0 ∧
      (cycleGraph 5).adjMatrix ℂ *ᵥ pentagonVector j =
        ((2 * Real.cos (2 * Real.pi * j.val / 5) : ℝ) : ℂ) • pentagonVector j := by
  let z := fifthRoot ^ j.val
  have hz : z ^ 5 = 1 := by
    rw [show z = fifthRoot ^ j.val from rfl, ← pow_mul, Nat.mul_comm, pow_mul,
      fifthRoot_primitive.pow_eq_one, one_pow]
  have step (r : Fin 5) : z ^ (r + 1).val = z ^ r.val * z := by
    rw [Fin.val_add, ← pow_eq_pow_mod _ hz]
    exact pow_succ z r.val
  have cos : ((2 * Real.cos (2 * Real.pi * j.val / 5) : ℝ) : ℂ) = z + z⁻¹ := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos,
      neg_mul, Complex.exp_neg]
    suffices he : Complex.exp (((2 * Real.pi * j.val / 5 : ℝ) : ℂ) * I) = z by rw [he]
    unfold z fifthRoot
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  constructor
  · intro he
    exact Complex.exp_ne_zero _ (congrFun he 0)
  · funext r
    have hne : r - 1 ≠ r + 1 := by
      simp only [ne_eq, sub_eq_iff_eq_add, add_assoc r, left_eq_add]
      exact ne_of_beq_false rfl
    rw [adjMatrix_mulVec_apply, cycleGraph_neighborFinset (n := 3),
      Finset.sum_pair hne, Pi.smul_apply, smul_eq_mul, cos]
    simp only [pentagonVector_pow]
    have hprev : z ^ (r - 1).val * z = z ^ r.val := by rw [← step, sub_add_cancel]
    have hn : z ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    change z ^ (r - 1).val + z ^ (r + 1).val = (z + z⁻¹) * z ^ r.val
    rw [step, ← hprev, add_mul, mul_comm (z ^ (r - 1).val) z, inv_mul_cancel_left₀ hn]
    ring

private theorem pentagon_cos_spectrum :
    Finset.univ.val.map ((cycleGraph 5).isHermitian_adjMatrix ℂ).eigenvalues =
      Finset.univ.val.map (fun j : Fin 5 => 2 * Real.cos (2 * Real.pi * j.val / 5)) := by
  let F := (vandermonde fun j : Fin 5 => fifthRoot ^ j.val)ᵀ
  let d := fun j : Fin 5 => ((2 * Real.cos (2 * Real.pi * j.val / 5) : ℝ) : ℂ)
  have hF : IsUnit F.det := by
    unfold F
    rw [isUnit_iff_ne_zero, det_transpose, det_vandermonde_ne_zero_iff]
    exact fun i j h => Fin.ext (fifthRoot_primitive.pow_inj i.isLt j.isLt h)
  have hA : (cycleGraph 5).adjMatrix ℂ * F = F * diagonal d := by
    ext r j
    rw [Matrix.mul_apply', mul_diagonal, mul_comm]
    have he := congrFun (pentagon_eigenvector j).2 r
    simpa only [Matrix.mulVec, Pi.smul_apply, smul_eq_mul, funext (pentagonVector_pow j), F, d,
      transpose_apply, vandermonde_apply] using he
  have hchar : ((cycleGraph 5).adjMatrix ℂ).charpoly = (diagonal d).charpoly := by
    rw [← F.mul_nonsing_inv_cancel_right ((cycleGraph 5).adjMatrix ℂ) hF, hA,
      Matrix.charpoly_mul_comm, F.nonsing_inv_mul_cancel_left _ hF]
  have roots : ((cycleGraph 5).adjMatrix ℂ).charpoly.roots = Finset.univ.val.map d := by
    rw [hchar, charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
  rw [((cycleGraph 5).isHermitian_adjMatrix ℂ).roots_charpoly_eq_eigenvalues] at roots
  change Finset.univ.val.map (fun j =>
    (((cycleGraph 5).isHermitian_adjMatrix ℂ).eigenvalues j : ℂ)) = _ at roots
  have hr := congrArg (Multiset.map Complex.re) roots
  simpa only [Multiset.map_map, Function.comp_def, d, Complex.ofReal_re] using hr

/-- The five eigenvalues, with both repeated eigenvalues kept twice. -/
theorem pentagon_eigenvalues :
    Finset.univ.val.map ((cycleGraph 5).isHermitian_adjMatrix ℂ).eigenvalues =
      (([2, (Real.sqrt 5 - 1) / 2, -(1 + Real.sqrt 5) / 2, -(1 + Real.sqrt 5) / 2,
        (Real.sqrt 5 - 1) / 2] : List ℝ) : Multiset ℝ) := by
  rw [pentagon_cos_spectrum, Fin.univ_val_map]
  have hq : 2 * Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 2 := by
    rw [mul_div_assoc, Real.cos_two_mul, Real.cos_pi_div_five]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hp : 2 * Real.cos (4 * Real.pi / 5) = -(1 + Real.sqrt 5) / 2 := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_five]
    ring
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.cast_zero,
    Nat.cast_succ, mul_zero, zero_div, Real.cos_zero, mul_one]
  norm_num only [mul_one]
  rw [show 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring,
    show 2 * Real.pi * 3 / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring,
    show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring,
    Real.cos_two_pi_sub, Real.cos_two_pi_sub, hq, hp]

/-- The value s⁺(C₅) giving the pentagon deficit in `lem:cycle`. -/
theorem graphPositiveEnergy_pentagon :
    graphPositiveEnergy (cycleGraph 5) = 7 - Real.sqrt 5 := by
  have h := congrArg (fun μ : Multiset ℝ =>
    (μ.map fun x => if 0 < x then x ^ 2 else 0).sum) pentagon_eigenvalues
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hq : 0 < (Real.sqrt 5 - 1) / 2 := by nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  have hp : ¬ 0 < -(1 + Real.sqrt 5) / 2 := by linarith [Real.sqrt_nonneg (5 : ℝ)]
  simp only [Multiset.map_map, Function.comp_def] at h
  rw [graphPositiveEnergy, positiveEnergy, Finset.sum_eq_multiset_sum]
  refine h.trans ?_
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, ite_eq_left hq, ite_eq_right hp,
    ite_eq_left (by norm_num : (0 : ℝ) < 2)]
  norm_num
  nlinarith

end PositiveSquareEnergy
