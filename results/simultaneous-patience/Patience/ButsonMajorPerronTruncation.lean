module
public import Patience.ButsonMajorPerronFormula

/-! # Hildebrand–Tenenbaum (4.6): actual near/far cutoff of the remainder -/

@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

/-- Actual weighted friable mass of the near-cutoff logarithmic window. -/
def smoothPerronNearMass (x y a r : ℝ) : ℝ :=
  ∑' n : Nat.factoredNumbers (saddlePrimes y),
    if |log (x/(n.val:ℝ))|≤r then (n.val:ℝ)^(-a) else 0

/-- Exact two terms in the source truncation error reduction (4.6),
with an arbitrary positive logarithmic window r. -/
theorem smoothPerronContour_count_error_near {x a T r : ℝ} (hx : 0<x) (ha : 0<a)
    (hT : 0<T) (hr : 0<r) (y : ℝ) :
    ‖smoothPerronContour x y a T - (friableCountReal x y:ℂ)‖ ≤
      2*x^a*(friableRealZeta y a/(T*r)+smoothPerronNearMass x y a r) := by
  let N := Nat.factoredNumbers (saddlePrimes y)
  let f (n : N) : ℝ := (n.val:ℝ)^(-a)
  let g (n : N) : ℝ := if |log (x/(n.val:ℝ))|≤r then f n else 0
  let V (n : N) := f n*smoothPerronErrorWeight T (x/(n.val:ℝ))
  have hf₀ (n : N) : 0≤f n := by unfold f; positivity
  have hf := hasSum_friableRealZeta y ha
  have hg : Summable g := by
    refine hf.summable.of_nonneg_of_le ?_ ?_
    · intro n
      unfold g
      split_ifs
      · exact hf₀ n
      · exact le_rfl
    · intro n
      unfold g
      split_ifs
      · exact le_rfl
      · exact hf₀ n
  have hV : Summable V := hf.summable.of_nonneg_of_le
    (fun n => mul_nonneg (hf₀ n) (by
      unfold smoothPerronErrorWeight
      split_ifs
      · exact zero_le_one
      · exact le_min zero_le_one (inv_nonneg.mpr (mul_nonneg hT.le (abs_nonneg _)))))
    (fun n => mul_le_of_le_one_right (hf₀ n) (by
      unfold smoothPerronErrorWeight
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _))
  have hpoint (n : N) : V n ≤ f n/(T*r) + g n := by
    let z := x/(n.val:ℝ)
    have hd : 0<T*r := mul_pos hT hr
    unfold V g
    by_cases hh : |log z|≤r
    · change f n*smoothPerronErrorWeight T z ≤ f n/(T*r)+(if |log z|≤r then f n else 0)
      rw [ite_eq_left hh]
      exact (mul_le_of_le_one_right (hf₀ n) (by
        unfold smoothPerronErrorWeight
        split_ifs
        · exact le_rfl
        · exact min_le_left _ _)).trans (le_add_of_nonneg_left (div_nonneg (hf₀ n) hd.le))
    · change f n*smoothPerronErrorWeight T z ≤ f n/(T*r)+(if |log z|≤r then f n else 0)
      have hn : z≠1 := by
        intro he
        apply hh
        simp [he,hr.le]
      rw [ite_eq_right hh,add_zero,smoothPerronErrorWeight,ite_eq_right hn,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
        (inv_anti₀ hd (mul_le_mul_of_nonneg_left (lt_of_not_ge hh).le hT.le))) (hf₀ n)
  have hv : (∑' n, V n) ≤ friableRealZeta y a/(T*r)+smoothPerronNearMass x y a r := by
    calc
      _ ≤ (∑' n, (f n/(T*r) + g n)) := hV.tsum_le_tsum hpoint ((hf.summable.div_const _).add hg)
      _ = _ := by
        rw [(hf.summable.div_const _).tsum_add hg,tsum_div_const,hf.tsum_eq]
        rfl
  exact (smoothPerronContour_count_error hx ha hT y).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))

/-- Source window `r=T^(-1/2)`, with the matching inverse square-root
power on the far part of the truncated Perron error. -/
theorem smoothPerronContour_count_error_sqrt {x a T : ℝ} (hx : 0<x) (ha : 0<a)
    (hT : 0<T) (y : ℝ) :
    ‖smoothPerronContour x y a T - (friableCountReal x y:ℂ)‖ ≤
      2*x^a*(friableRealZeta y a/√T+smoothPerronNearMass x y a (√T)⁻¹) := by
  have h : T*(√T)⁻¹=√T := by
    calc
      _ = (√T)^2*(√T)⁻¹ := by rw [sq_sqrt hT.le]
      _ = _ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ (sqrt_pos.mpr hT).ne',mul_one]
  simpa only [h] using smoothPerronContour_count_error_near hx ha hT
    (inv_pos.mpr (sqrt_pos.mpr hT)) y

end
end Patience.Sharp
