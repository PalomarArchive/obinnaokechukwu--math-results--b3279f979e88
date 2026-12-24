module
public import Patience.ButsonMinorMomentSpacingKernel

/-! Finite positive Fourier smoothing used before summing the spacing
kernel over pairs. -/

@[expose] public section
namespace Patience.Sharp
open Finset MeasureTheory
noncomputable section

/-- The degree-N finite Fourier sum on the unit circle. -/
def momentDirichlet (N : ℕ) (x : UnitAddCircle) : ℂ :=
  ∑ j ∈ range N, AddCircle.fourier (j:ℤ) x

/-- The positive Fejér kernel, in the difference-of-frequencies
representation with N terms on each side. -/
def momentFejer (N : ℕ) (x : UnitAddCircle) : ℂ :=
  (N:ℂ)⁻¹ * (momentDirichlet N x * star (momentDirichlet N x))

/-- The Fejér polynomial has the exact double-sum expansion, with no
untruncated frequencies. -/
theorem momentFejer_eq_double_sum (N : ℕ) (x : UnitAddCircle) :
    momentFejer N x = (N:ℂ)⁻¹ *
      ∑ j∈range N, ∑ k∈range N, AddCircle.fourier ((j:ℤ)-k) x := by
  rw [momentFejer,momentDirichlet, star_sum, Finset.sum_mul]
  congr 1
  refine sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  change AddCircle.fourier (j:ℤ) x * (starRingEnd ℂ) (AddCircle.fourier (k:ℤ) x) = _
  rw [←AddCircle.fourier_neg, sub_eq_add_neg, AddCircle.fourier_add]

/-- Fejér smoothing preserves a band of differences and converts the
pair sum into a genuine finite Fourier energy expression. -/
theorem momentFejer_translate_integral (f : UnitAddCircle → ℂ) (N : ℕ)
    (z : UnitAddCircle) (hf : Integrable f AddCircle.haarAddCircle) :
    (∫ t : UnitAddCircle, momentFejer N (z-t)*f t ∂AddCircle.haarAddCircle) =
      (N:ℂ)⁻¹ * ∑ j∈range N, ∑ k∈range N,
        AddCircle.fourier ((j:ℤ)-k) z * AddCircle.fourierCoeff f ((j:ℤ)-k) := by
  simp_rw [momentFejer_eq_double_sum,mul_assoc,Finset.sum_mul]
  rw [integral_const_mul]
  have htr (a : ℤ) (t : UnitAddCircle) :
      AddCircle.fourier a (z-t) =
        AddCircle.fourier a z * AddCircle.fourier (-a) t := by
    simp only [AddCircle.fourier_apply, sub_eq_add_neg, smul_add, smul_neg, AddCircle.toCircle_add,
      Circle.coe_mul,neg_smul]
  have hi (a : ℤ) :
      Integrable (fun t : UnitAddCircle => AddCircle.fourier a (z-t)*f t) AddCircle.haarAddCircle := by
    simp_rw [htr,mul_assoc]
    exact (hf.fourier_smul (-a)).const_mul _
  congr 1
  rw [integral_finsetSum (range N) (f := fun j t => ∑ k∈range N,
    AddCircle.fourier ((j:ℤ)-k) (z-t)*f t)
    (fun j _ => integrable_finsetSum (range N) (f := fun k t =>
      AddCircle.fourier ((j:ℤ)-k) (z-t)*f t) (fun k _ => hi ((j:ℤ)-k)))]
  refine sum_congr rfl (fun j _ => ?_)
  rw [integral_finsetSum (range N) (f := fun k t =>
    AddCircle.fourier ((j:ℤ)-k) (z-t)*f t) (fun k _ => hi ((j:ℤ)-k))]
  refine sum_congr rfl (fun k _ => ?_)
  simp_rw [htr,mul_assoc,integral_const_mul,AddCircle.fourierCoeff,smul_eq_mul]


/-- Fourier sum of the actual finite set of phases. -/
def momentPhaseFourier (T : Finset UnitAddCircle) (n : ℤ) : ℂ :=
  ∑ x∈T, AddCircle.fourier n x

private theorem unit_fourier_sub_point (n : ℤ) (x y : UnitAddCircle) :
    AddCircle.fourier n (x-y) = AddCircle.fourier n x * AddCircle.fourier (-n) y := by
  simp only [AddCircle.fourier_apply, sub_eq_add_neg, smul_add, smul_neg,
    AddCircle.toCircle_add, Circle.coe_mul, neg_smul]

/-- The Fourier sum over actual phase differences is a squared
modulus, not a new or independent spectral weight. -/
theorem momentPhaseFourier_pair (T : Finset UnitAddCircle) (n : ℤ) :
    (∑ x∈T, ∑ y∈T, AddCircle.fourier n (x-y)) =
      (‖momentPhaseFourier T n‖^2:ℝ) := by
  have he : (∑ y∈T, AddCircle.fourier (-n) y) = star (momentPhaseFourier T n) := by
    rw [momentPhaseFourier,star_sum]
    apply sum_congr rfl
    intro y _
    exact AddCircle.fourier_neg
  simp_rw [unit_fourier_sub_point,←Finset.mul_sum,←Finset.sum_mul,he]
  change momentPhaseFourier T n * (starRingEnd ℂ) (momentPhaseFourier T n) = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The finite smoothed pair sum has exact Fourier energy weights for
the given phases. -/
theorem momentFejer_pair_integral (f : UnitAddCircle → ℂ) (N : ℕ)
    (hf : Integrable f AddCircle.haarAddCircle) (T : Finset UnitAddCircle) :
    (∑ x∈T, ∑ y∈T, ∫ t : UnitAddCircle, momentFejer N (x-y-t)*f t ∂AddCircle.haarAddCircle) =
      (N:ℂ)⁻¹ * ∑ j∈range N, ∑ k∈range N,
        (‖momentPhaseFourier T ((j:ℤ)-k)‖^2:ℝ) * AddCircle.fourierCoeff f ((j:ℤ)-k) := by
  simp_rw [momentFejer_translate_integral f N _ hf, ←Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_comm (s:=T) (t:=range N)]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  simp_rw [←Finset.sum_mul,momentPhaseFourier_pair]

end
end Patience.Sharp
