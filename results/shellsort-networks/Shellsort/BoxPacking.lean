module

public import Shellsort.ShortFibers
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-! # Packing a circle of labels by measurable product boxes (Proposition 5)
Open metric balls of radius h/2 have the same Haar length as the manuscript's
half-open intervals. They are strictly disjoint at center distance h, including
tangency. Centers need merely be measurable in the label.
-/

open MeasureTheory Set Metric
namespace Shellsort

/-- If every pair of labels at distance at least one is separated in one coordinate,
the product of the inverse side fractions covers the length of the label circle. -/
theorem box_packing {T q : ℝ} [hT : Fact (0<T)] [hq : Fact (0<q)] (hT2 : 2 ≤ T)
    {ι : Type*} [Fintype ι] (side : ι → ℝ) (hp : ∀ i, 0 < side i)
    (hq' : ∀ i, side i ≤ q) (c : ι → AddCircle T → AddCircle q) (hm : ∀ i, Measurable (c i))
    (hsep : ∀ s t : AddCircle T, 1 ≤ ‖s-t‖ → ∃ i, side i ≤ dist (c i s) (c i t)) :
    T ≤ ∏ i, q / side i := by
  classical
  let X := AddCircle T
  let Y := ι → AddCircle q
  let S : Set (X × Y) := ⋂ i, {xy | dist (xy.2 i) (c i xy.1) < side i / 2}
  have ms : MeasurableSet S := MeasurableSet.iInter fun i =>
    measurableSet_lt (((measurable_pi_apply i).comp measurable_snd).dist ((hm i).comp measurable_fst)) measurable_const
  have hball (i : ι) (x : X) : volume (ball (c i x) (side i/2)) = ENNReal.ofReal (side i) := by
    rw [measure_congr AddCircle.closedBall_ae_eq_ball.symm, AddCircle.volume_closedBall]
    have : 2 * (side i / 2) = side i := by ring
    rw [this, min_eq_right (hq' i)]
  have hrow (x : X) : volume (Prod.mk x ⁻¹' S) = ∏ i, ENNReal.ofReal (side i) := by
    have he : Prod.mk x ⁻¹' S = univ.pi (fun i => ball (c i x) (side i/2)) := by
      ext y; simp only [S, mem_preimage, mem_iInter, mem_ofPred_eq]; change _ ↔ ∀ i ∈ (Set.univ : Set ι), dist (y i) (c i x) < side i / 2; simp
    rw [he, volume_pi_pi]
    exact Finset.prod_congr rfl fun i _ => hball i x
  have hcol (y : Y) : volume ((fun x : X => (x,y)) ⁻¹' S) ≤ 1 := by
    apply volume_short_fiber hT2 _ (ms.preimage (measurable_id.prodMk measurable_const))
    intro s hs t ht
    by_contra! hfar
    obtain ⟨i,hi⟩ := hsep _ _ hfar
    have H (x : X) (hh : (x,y) ∈ S) : dist (y i) (c i x) < side i / 2 := Set.mem_iInter.1 hh i
    have Hs := H s hs; have Ht := H t ht
    linarith [dist_triangle_left (c i s) (c i t) (y i)]
  have H : (∏ i, ENNReal.ofReal (side i)) * ENNReal.ofReal T ≤ (ENNReal.ofReal q) ^ Fintype.card ι := by
    calc
      _ = (volume.prod volume) S := by rw [Measure.prod_apply ms]; simp_rw [hrow]; simp [X]
      _ ≤ ∫⁻ _ : Y, (1 : ENNReal) := by rw [Measure.prod_apply_symm ms]; exact lintegral_mono hcol
      _ = _ := by rw [lintegral_one]; change (Measure.pi (fun _ : ι => (volume : Measure (AddCircle q)))) univ = _; rw [Measure.pi_univ]; simp
  have H' := ENNReal.toReal_mono (by finiteness) H
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod] at H'
  simp only [ENNReal.toReal_ofReal (le_of_lt (hp _)),ENNReal.toReal_ofReal hT.out.le,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hq.out.le] at H'
  rw [Finset.prod_div_distrib, le_div_iff₀ (Finset.prod_pos fun i _ => hp i)]
  simpa [mul_comm] using H'

end Shellsort
