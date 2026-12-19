module

public import PositiveSquareEnergy.PentagonSpectrum
public import PositiveSquareEnergy.PhaseDeterminant
public import PositiveSquareEnergy.CycleBounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# The pentagon phase and its weighted integral

The two repeated eigenvalues of the five-cycle give two equal quadratic
factors in the determinant. The normalized integral in `lem:cycle` is the
ordinary pentagon deficit, with a factor of g² after positive dilation.
-/

namespace PositiveSquareEnergy

open SimpleGraph MeasureTheory Set Real
open Complex (I)

/-- The comparison function Φ of `lem:cycle`. -/
noncomputable def pentagonPhase (x : ℝ) : ℝ := arctan (2 / (x ^ 5 + 5 * x ^ 3 + 5 * x))

theorem pentagonPhase_pos {x : ℝ} (hx : 0 < x) : 0 < pentagonPhase x := by
  apply Real.arctan_pos.mpr
  positivity

/-- The ordinary pentagon has constant determinant imaginary part two. -/
theorem det_phaseMatrix_pentagon (x : ℝ) :
    (phaseMatrix ((cycleGraph 5).adjMatrix ℂ) x).det =
      ((x ^ 5 + 5 * x ^ 3 + 5 * x : ℝ) : ℂ) + 2 * I := by
  rw [det_phaseMatrix_eq_prod _ ((cycleGraph 5).isHermitian_adjMatrix ℂ)]
  let f (y : ℝ) := (x : ℂ) + I * y
  let q := (Real.sqrt 5 - 1) / 2
  let p := -(1 + Real.sqrt 5) / 2
  have hp : f q * f p = (x : ℂ) ^ 2 - I * x + 1 := by
    have hs : (↑(Real.sqrt 5) : ℂ) ^ 2 = 5 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    unfold f q p
    push_cast
    linear_combination -(I ^ 2) / 4 * hs - Complex.I_sq
  have he : (∏ i, f (((cycleGraph 5).isHermitian_adjMatrix ℂ).eigenvalues i)) =
      f 2 * (f q * f p) ^ 2 := by
    have h := congrArg (fun μ : Multiset ℝ => (μ.map f).prod) pentagon_eigenvalues
    simp only [Multiset.map_map, Function.comp_def] at h
    rw [Finset.prod_eq_multiset_prod]
    refine h.trans ?_
    simp only [q, p, Multiset.map_coe, List.map_cons, List.map_nil, Multiset.prod_coe,
      List.prod_cons, List.prod_nil]
    ring
  rw [he, hp]
  unfold f
  push_cast
  linear_combination (-3 * (x : ℂ) ^ 3 - 4 * x + 2 * I * x ^ 2) * Complex.I_sq

theorem det_phaseMatrix_pentagon_re_pos {x : ℝ} (hx : 0 < x) :
    0 < (phaseMatrix ((cycleGraph 5).adjMatrix ℂ) x).det.re := by
  rw [det_phaseMatrix_pentagon]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  positivity

/-- The principal arctangent agrees with the entire normalized spectral phase on x > 0. -/
theorem phase_pentagon :
    EqOn (phase _ ((cycleGraph 5).isHermitian_adjMatrix ℂ)) pentagonPhase (Ioi 0) := by
  have ha := phase_eq_arg_of_re_pos _ ((cycleGraph 5).isHermitian_adjMatrix ℂ)
    (fun _ hx => det_phaseMatrix_pentagon_re_pos hx)
  intro x hx
  refine (ha hx).trans ?_
  refine (arg_eq_arctan_of_re_pos _ (det_phaseMatrix_pentagon_re_pos hx)).trans ?_
  rw [det_phaseMatrix_pentagon]
  unfold pentagonPhase
  generalize x ^ 5 + 5 * x ^ 3 + 5 * x = y
  simp

private theorem trace_pentagon : ((cycleGraph 5).adjMatrix ℂ).trace = 0 := by
  simp [Matrix.trace]

theorem integrableOn_mul_pentagonPhase :
    IntegrableOn (fun x => x * pentagonPhase x) (Ioi 0) := by
  refine (integrableOn_mul_phase _ ((cycleGraph 5).isHermitian_adjMatrix ℂ)
    trace_pentagon).congr_fun ?_ measurableSet_Ioi
  exact fun x hx => congrArg (x * ·) (phase_pentagon hx)

/-- The normalized integral is the number of edges less the positive square energy. -/
theorem integral_mul_pentagonPhase_eq_energy :
    2 / π * (∫ x in Ioi (0 : ℝ), x * pentagonPhase x) =
      5 - graphPositiveEnergy (cycleGraph 5) := by
  have he : (cycleGraph 5).edgeFinset.card = 5 := by
    have hd := (cycleGraph 5).sum_degrees_eq_twice_card_edges
    simp only [cycleGraph_degree_three_le (n := 2), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hd
    omega
  have hs := graph_energy_sum (cycleGraph 5)
  rw [he, Nat.cast_ofNat] at hs
  have hi := integral_mul_phase _ ((cycleGraph 5).isHermitian_adjMatrix ℂ) trace_pentagon
  have heq : EqOn (fun t => t * phase _ ((cycleGraph 5).isHermitian_adjMatrix ℂ) t)
      (fun t => t * pentagonPhase t) (Ioi 0) := fun t ht => congrArg (t * ·) (phase_pentagon ht)
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, hi, ← mul_assoc]
  have hπ : 2 / π * (-π / 4) = -(1 / 2 : ℝ) := by
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [hπ]
  unfold graphPositiveEnergy graphNegativeEnergy at *
  linarith

theorem integral_mul_pentagonPhase :
    2 / π * (∫ x in Ioi (0 : ℝ), x * pentagonPhase x) = pentagonDeficit := by
  rw [integral_mul_pentagonPhase_eq_energy, graphPositiveEnergy_pentagon, pentagonDeficit]
  ring

theorem integrableOn_mul_pentagonPhase_div {g : ℝ} (hg : 0 < g) :
    IntegrableOn (fun t => t * pentagonPhase (t / g)) (Ioi 0) := by
  have he := integrableOn_Ioi_comp_mul_left_iff (fun t => t * pentagonPhase (t / g)) 0 hg
  rw [mul_zero] at he
  apply he.mp
  simpa only [IntegrableOn, mul_div_cancel_left₀ _ hg.ne', mul_assoc] using
    integrableOn_mul_pentagonPhase.const_mul g

/-- The factor g² in the integrated comparison of `lem:cycle`. -/
theorem integral_mul_pentagonPhase_div {g : ℝ} (hg : 0 < g) :
    2 / π * (∫ t in Ioi (0 : ℝ), t * pentagonPhase (t / g)) =
      pentagonDeficit * g ^ 2 := by
  have he := integral_comp_mul_left_Ioi' (fun t => t * pentagonPhase (t / g)) 0 hg
  rw [mul_zero] at he
  rw [← he, smul_eq_mul]
  simp only [mul_div_cancel_left₀ _ hg.ne', mul_assoc]
  rw [integral_const_mul, ← integral_mul_pentagonPhase]
  ring

end PositiveSquareEnergy
