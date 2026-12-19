module

public import PositiveSquareEnergy.Gap
public import PositiveSquareEnergy.Triangle
public import PositiveSquareEnergy.Cone

@[expose] public section

/-!
# The triangle condition and two Hermitian examples

Triangle products are independent of direction after taking real parts.
The strict bound applies to both signs on triangle-free support.
The explicit Hermitian triangle has zero phase and positive energy three.
-/

namespace PositiveSquareEnergy

open SimpleGraph Matrix
open Complex (I)
open scoped ComplexConjugate

variable {V : Type*} (A : Matrix V V ℂ) (hA : A.IsHermitian)

include hA in
/-- Reversal acts by conjugation on the directed product. -/
theorem triangle_product_reverse (u v w : V) :
    A u w * A w v * A v u = conj (A u v * A v w * A w u) := by
  rw [map_mul, map_mul]
  simp only [← Complex.star_def, hA.apply]
  ring

/-- A signing must have product +1 on each triangle. -/
theorem triangleCondition_iff_of_signing (G : SimpleGraph V)
    (hs : ∀ u v, G.Adj u v → A u v = 1 ∨ A u v = -1) :
    TriangleCondition A G ↔
      ∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → A u v * A v w * A w u = 1 := by
  constructor
  · intro h u v w huv hvw hwu
    have hpos := h u v w huv hvw hwu
    rcases hs u v huv with h₁ | h₁ <;> rcases hs v w hvw with h₂ | h₂ <;>
      rcases hs w u hwu with h₃ | h₃ <;> rw [h₁, h₂, h₃] at hpos ⊢ <;> norm_num at *
  · intro h u v w huv hvw hwu
    rw [h u v w huv hvw hwu]
    norm_num

variable [Fintype V] [DecidableEq V]

theorem hermitianGap_of_triangleFree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ i, A i i = 0) (hs : HasSupport A G) (hc : G.Connected)
    (hm : Fintype.card V + 1 ≤ G.edgeFinset.card) (he : EdgeBound A G) (hf : G.CliqueFree 3) :
    positiveEnergy A hA > (Fintype.card V : ℝ) + 1 / 16 ∧
    negativeEnergy A hA > (Fintype.card V : ℝ) + 1 / 16 := by
  have ht (B : Matrix V V ℂ) : TriangleCondition B G := by
    intro u v w huv hvw hwu
    exact (hf _ (is3Clique_triple_iff.mpr ⟨huv, hwu.symm, hvw⟩)).elim
  rw [negativeEnergy_eq_positiveEnergy_neg]
  refine ⟨hermitianGap V G A hA hd hs hc hm he (ht A), ?_⟩
  refine hermitianGap V G (-A) hA.neg ?_ ?_ hc hm ?_ (ht (-A))
  · simp [hd]
  · intro u v
    simpa using hs u v
  · intro u v huv
    simpa using he u v huv

open scoped ComplexOrder MatrixOrder in
/-- Positive energy is homogeneous of degree two under positive real scaling. -/
theorem positiveEnergy_smul {r : ℝ} (hr : 0 < r) :
    positiveEnergy (r • A) (hA.smul (IsSelfAdjoint.all r)) = r ^ 2 * positiveEnergy A hA := by
  rw [← frobeniusSq_posPart, ← frobeniusSq_posPart, CFC.posPart_smul_of_nonneg hr.le]
  simp only [frobeniusSq, Matrix.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, mul_pow, Finset.mul_sum]

/-- The three labels are numbered from zero, with the entry i at (2,0). -/
noncomputable def imaginaryTriangle : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, -I; 1, 0, 1; I, 1, 0]

theorem imaginaryTriangle_hermitian : imaginaryTriangle.IsHermitian := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [imaginaryTriangle]

theorem imaginaryTriangle_product :
    imaginaryTriangle 0 1 * imaginaryTriangle 1 2 * imaginaryTriangle 2 0 = I ∧
    ∀ u v w, (imaginaryTriangle u v * imaginaryTriangle v w * imaginaryTriangle w u).re = 0 := by
  constructor
  · simp [imaginaryTriangle]
  · intro u v w
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp [imaginaryTriangle]

theorem imaginaryTriangle_hypotheses :
    (∀ i, imaginaryTriangle i i = 0) ∧ HasSupport imaginaryTriangle ⊤ ∧
    (∀ u v, u ≠ v → ‖imaginaryTriangle u v‖ = 1) ∧
    EdgeBound imaginaryTriangle ⊤ ∧ TriangleCondition imaginaryTriangle ⊤ := by
  have hn : ∀ u v, u ≠ v → ‖imaginaryTriangle u v‖ = 1 := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [imaginaryTriangle]
  refine ⟨?_, ?_, hn, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [imaginaryTriangle]
  · intro u v
    change u ≠ v ↔ u ≠ v ∧ imaginaryTriangle u v ≠ 0
    refine ⟨fun huv => ⟨huv, ?_⟩, And.left⟩
    exact norm_ne_zero_iff.mp ((hn u v huv).trans_ne one_ne_zero)
  · exact fun u v huv => (hn u v huv).ge
  · exact fun u v w _ _ _ => (imaginaryTriangle_product.2 u v w).ge

theorem det_phaseMatrix_imaginaryTriangle (t : ℝ) :
    (phaseMatrix imaginaryTriangle t).det = ((t ^ 3 + 3 * t : ℝ) : ℂ) := by
  have h := det_diagonal_add_I_smul_of_three (Equiv.refl _) imaginaryTriangle
    imaginaryTriangle_hermitian imaginaryTriangle_hypotheses.1 (fun _ => t)
  have hs : (t : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      diagonal (fun _ => (t : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [phaseMatrix, hs, h]
  simp [imaginaryTriangle]
  ring

/-- The normalized phase vanishes on the whole positive ray. -/
theorem phase_imaginaryTriangle {t : ℝ} (ht : 0 < t) :
    phase imaginaryTriangle imaginaryTriangle_hermitian t = 0 := by
  have hpos : ∀ s : ℝ, 0 < s → 0 < (phaseMatrix imaginaryTriangle s).det.re := by
    intro s hs
    rw [det_phaseMatrix_imaginaryTriangle, Complex.ofReal_re]
    positivity
  refine (phase_eq_arg_of_re_pos _ imaginaryTriangle_hermitian hpos ht).trans ?_
  change (phaseMatrix imaginaryTriangle t).det.arg = 0
  rw [det_phaseMatrix_imaginaryTriangle]
  exact Complex.arg_ofReal_of_nonneg (by positivity)

theorem positiveEnergy_imaginaryTriangle :
    positiveEnergy imaginaryTriangle imaginaryTriangle_hermitian = 3 := by
  have ht : imaginaryTriangle.trace = 0 := by
    simp [Matrix.trace, imaginaryTriangle_hypotheses.1]
  have h := integral_mul_phase _ imaginaryTriangle_hermitian ht
  have hz : Set.EqOn (fun t => t * phase imaginaryTriangle imaginaryTriangle_hermitian t)
      (fun _ => (0 : ℝ)) (Set.Ioi 0) :=
    fun _ ht => mul_eq_zero_of_right _ (phase_imaginaryTriangle ht)
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hz, MeasureTheory.integral_zero] at h
  have he := energy_sum_eq_sum_norm_sq _ imaginaryTriangle_hermitian
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
      (div_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero) (by norm_num)))
  have hmass : ∑ i, ∑ j, ‖imaginaryTriangle i j‖ ^ 2 = 6 := by
    norm_num [Fin.sum_univ_three, imaginaryTriangle]
  rw [hmass] at he
  linarith

end PositiveSquareEnergy
