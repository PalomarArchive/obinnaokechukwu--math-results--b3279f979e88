module
public import Patience.ButsonMinorMomentDiscrepancyBall

/-! The near-zero upper-count half of Erdős–Turán discrepancy,
sufficient for the row localization step in Harper §4. -/

@[expose] public section
namespace Patience.Sharp
open Finset MeasureTheory Real
noncomputable section

private theorem momentSpacingKernel_one_zero (δ : ℝ) (z : UnitAddCircle) :
    momentSpacingKernel 1 0 δ z = momentArcIndicator δ z := by
  have hF : (univ : Finset (Fin 1)) = {0} := by
    ext i
    simp only [mem_univ,mem_singleton,true_iff]
    exact Subsingleton.elim i 0
  have hZ : (univ : Finset (ZMod 1)) = {0} := by
    ext i
    simp only [mem_univ,mem_singleton,true_iff]
    exact Subsingleton.elim i 0
  simp only [momentSpacingKernel, momentRationalTranslate, Finset.sum_apply, hF,
    Finset.sum_singleton, momentTranslateTerm, divisorTranslateAverage, Fin.val_zero,
    zero_add, hZ, Nat.cast_one, inv_one, map_zero, add_zero, one_mul,
    momentSpacingBase, momentArcIndicator, Set.indicator, Metric.mem_closedBall,
    dist_eq_norm, sub_zero, zero_mul, add_zero, inv_one]
  by_cases h : ‖z‖≤δ <;> simp [h]

private theorem momentArcIndicator_smooth_le {N : ℕ} (hN : 0<N) (δ : ℝ) (x : UnitAddCircle) :
    (momentArcIndicator δ x).re ≤ 24 *
      (∫ t : UnitAddCircle, momentFejer N (x-t) *
        momentArcIndicator (min (1/2) (δ+1/(6*(N:ℝ)))) t ∂AddCircle.haarAddCircle).re := by
  simpa only [momentSpacingKernel_one_zero] using
    momentSpacingKernel_smooth_le hN 1 (X:=0) (Δ:=δ) (by norm_num) (Nat.cast_nonneg _) x

/-- The completely concrete positive-frequency Fourier upper count
for an arbitrary finite indexed list of unit-circle points. Repeated
phases are permitted. -/
theorem momentArc_count_upper {ι : Type*} {N : ℕ} (hN : 0<N) {δ : ℝ} (hδ : 0≤δ)
    (S : Finset ι) (θ : ι → UnitAddCircle) :
    (((S.filter (fun a => ‖θ a‖≤δ)).card):ℝ) ≤
      24 * (2*(δ+1/(6*(N:ℝ)))*S.card +
        2*∑ n∈Ico 1 N, ‖∑ a∈S, AddCircle.fourier (n:ℤ) (θ a)‖/(π*(n:ℝ))) := by
  classical
  let E := min (1/2) (δ+1/(6*(N:ℝ)))
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hE0 : 0≤E := le_min (by norm_num) (by positivity)
  have hEh : E≤1/2 := min_le_left _ _
  let w (n : ℤ) := ∑ a∈S, AddCircle.fourier n (θ a)
  let g (n : ℕ) : ℝ := if n=0 then 2*E*S.card else ‖w (n:ℤ)‖/(π*(n:ℝ))
  have hw0 : ‖w 0‖=(S.card:ℝ) := by simp [w]
  have hw (n : ℤ) : ‖w n‖=‖w (n.natAbs:ℤ)‖ := by
    have hneg (m : ℤ) : w (-m)=(starRingEnd ℂ) (w m) := by simp [w,map_sum]
    cases n with
    | ofNat j => rfl
    | negSucc j =>
      have he : Int.negSucc j = -(↑((Int.negSucc j).natAbs):ℤ) := by omega
      conv_lhs => rw [he,hneg,Complex.norm_conj]
  let J (x : UnitAddCircle) := ∫ t : UnitAddCircle,
    momentFejer N (x-t) * momentArcIndicator E t ∂AddCircle.haarAddCircle
  have hcard : (∑ a∈S, (momentArcIndicator δ (θ a)).re) =
      ((S.filter (fun a => ‖θ a‖≤δ)).card:ℝ) := by
    rw [Finset.card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro a _
    by_cases h : ‖θ a‖≤δ <;> simp [momentArcIndicator,Set.indicator,Metric.mem_closedBall,dist_eq_norm,h]
  have hlocal : (∑ a∈S, (momentArcIndicator δ (θ a)).re) ≤ 24 * (∑ a∈S, J (θ a)).re := by
    rw [Complex.re_sum,Finset.mul_sum]
    exact sum_le_sum (fun a _ => momentArcIndicator_smooth_le hN δ (θ a))
  have hJ : (∑ a∈S, J (θ a)) = (N:ℂ)⁻¹ * ∑ j∈range N, ∑ k∈range N,
      w ((j:ℤ)-k) * AddCircle.fourierCoeff (momentArcIndicator E) ((j:ℤ)-k) := by
    simp only [J,momentFejer_translate_integral _ N _ (momentArcIndicator_integrable E),
      ←Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_comm (s:=S) (t:=range N), ←Finset.sum_mul, w]
  have hterm (n : ℤ) :
      ‖w n * AddCircle.fourierCoeff (momentArcIndicator E) n‖ ≤ g n.natAbs := by
    rw [norm_mul]
    by_cases hz : n=0
    · rw [hz,Int.natAbs_zero,momentArcIndicator_fourier_zero hE0 hEh,Complex.norm_real,
        Real.norm_of_nonneg (by positivity),hw0]
      simp only [g,ite_eq_left rfl]
      ring_nf
      rfl
    · have hnat := Int.natAbs_ne_zero.mpr hz
      simp only [g,ite_eq_right hnat]
      rw [hw n, div_eq_mul_inv, ← one_div]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa using momentArcIndicator_fourier_norm_le hE0 hEh hz
  have hnorm : ‖∑ a∈S, J (θ a)‖ ≤ g 0 + 2*∑ n∈Ico 1 N, g n := by
    rw [hJ,norm_mul,norm_inv,Complex.norm_natCast]
    have hcount := momentFejer_differences_count hN (f:=g) (fun n => by
      dsimp [g]
      split <;> positivity)
    have hh :
        ‖∑ j∈range N, ∑ k∈range N, w ((j:ℤ)-k) *
          AddCircle.fourierCoeff (momentArcIndicator E) ((j:ℤ)-k)‖ ≤
        ∑ j∈range N, ∑ k∈range N, g ((j:ℤ)-k).natAbs := by
      refine (norm_sum_le _ _).trans (sum_le_sum (fun j _ => (norm_sum_le _ _).trans
        (sum_le_sum (fun k _ => hterm ((j:ℤ)-k)))))
    refine (mul_le_mul_of_nonneg_left (hh.trans hcount) (by positivity)).trans_eq ?_
    rw [←mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]
  have hpos : (∑ n∈Ico 1 N, g n) = ∑ n∈Ico 1 N, ‖w (n:ℤ)‖/(π*(n:ℝ)) := by
    refine sum_congr rfl (fun n hn0 => ?_)
    have hne : n≠0 := by have hh := (mem_Ico.mp hn0).1; omega
    exact ite_eq_right hne
  rw [←hcard]
  refine hlocal.trans ((mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)).trans ?_)
  refine (mul_le_mul_of_nonneg_left hnorm (by norm_num)).trans ?_
  rw [hpos]
  change 24*(2*E*S.card+2*∑ n∈Ico 1 N, ‖w (n:ℤ)‖/(π*(n:ℝ))) ≤ _
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    (Nat.cast_nonneg _)

end
end Patience.Sharp
