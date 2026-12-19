module

public import Shellsort.WindingRank
public import Shellsort.CircleWave

@[expose] public section

/-! # Averaging actual simultaneous inversions
The measurable objects are crossing events, not a choice of ranked permutation
as a function of the phase. For each phase a single existential rank witnesses
all its events. This avoids imposing an unneeded measurable-choice assumption.
-/

open MeasureTheory Finset Set
namespace Shellsort

variable {q : ℝ} [hq : Fact (0 < q)] {n : ℕ}

/-- A finite family of measured events with bounded point multiplicity. -/
private theorem sum_measureReal_le_of_overlap {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] [Fintype ι] (E : ι → Set α)
    (hm : ∀ i, MeasurableSet (E i)) (W : ℕ)
    [∀ (i : ι) (u : α), Decidable (u ∈ E i)]
    (hb : ∀ u, (Finset.univ.filter fun i => u ∈ E i).card ≤ W) :
    ∑ i, μ.real (E i) ≤ μ.real univ * W := by
  classical
  let f (i : ι) := (E i).indicator (1 : α → ℝ)
  have hInt : ∀ i, Integrable (f i) μ := fun i => (integrable_const 1).indicator (hm i)
  calc
    ∑ i, μ.real (E i) = ∫ u, ∑ i, f i u ∂μ := by
      rw [integral_finsetSum univ (fun i _ => hInt i)]
      exact Finset.sum_congr rfl fun i _ => (integral_indicator_one (hm i)).symm
    _ ≤ ∫ _ : α, (W : ℝ) ∂μ := by
      apply integral_mono (integrable_finsetSum _ (fun i _ => hInt i)) (integrable_const _)
      intro u
      simpa [f, Set.indicator_apply, Finset.sum_boole] using (show
        (((Finset.univ.filter fun i => u ∈ E i).card : ℕ):ℝ) ≤ (W:ℝ) by exact_mod_cast hb u)
    _ = μ.real univ * W := by rw [integral_const, smul_eq_mul]

omit hq in
private theorem windingPair_shift (a U : AddCircle q) (i j : Fin n) (hij : i ≤ j) :
    (i.val • a + U) + (j.val-i.val) • a = U+j.val • a := by
  rw [add_comm (i.val • a) U, add_assoc, ← add_nsmul]
  congr 2; exact Nat.add_sub_of_le hij

/-- Sum of lengths of the qualifying pair events is bounded by the exact maximum W.
The family indexes distinct physical pairs. Its shifts need not be independent. -/
theorem winding_lengths_le {ι : Type*} [Fintype ι] (a : AddCircle q)
    (prior : List ℕ) (hcontract : ∀ b ∈ prior, ‖b • a‖ < b) {h : ℕ}
    (l r : ι → Fin n) (hinj : Function.Injective fun v => (l v,r v))
    (hpos : ∀ v, l v < r v) (hdiv : ∀ v, h ∣ ((r v).val-(l v).val))
    (hsucc : ∀ v, (((r v).val-(l v).val : ℕ):ℝ) ≤ ‖((r v).val-(l v).val) • a‖) :
    ∑ v, (q/2 - (((r v).val-(l v).val : ℕ):ℝ)) ≤ q * (worst n prior h : ℝ) := by
  classical
  let E (v : ι) := (fun U : AddCircle q => (l v).val • a + U) ⁻¹'
    CircleWave.event (((r v).val-(l v).val) • a) (((r v).val-(l v).val : ℕ):ℝ)
  have hm : ∀ v, MeasurableSet (E v) := fun v => (CircleWave.measurableSet_event _ _).preimage
    (measurable_const.add measurable_id)
  have hp (v : ι) : 0 < (((r v).val-(l v).val : ℕ):ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (hpos v)
  have hμ (v : ι) : volume.real (E v) = q/2-(((r v).val-(l v).val : ℕ):ℝ) := by
    simp only [measureReal_def, E, measure_preimage_add, CircleWave.volume_event (hp v) (hsucc v)]
    apply ENNReal.toReal_ofReal
    have H := AddCircle.norm_le_half_period q (x:=((r v).val-(l v).val) • a) hq.out.ne'
    rw [abs_of_pos hq.out] at H; linarith [hsucc v]
  have hb (U : AddCircle q) : (Finset.univ.filter fun v => U ∈ E v).card ≤ worst n prior h := by
    obtain ⟨A,hA,he⟩ := exists_admissible_winding (n:=n) a U prior hcontract
    refine le_trans (b:=invCount h A) ?_ (invCount_le_worst _ _ _ hA)
    apply Finset.card_le_card_of_injOn (fun v => (l v,r v)) _ hinj.injOn
    intro v hv
    have hv' := (Finset.mem_filter.1 hv).2
    change (((r v).val-(l v).val : ℕ):ℝ) ≤
      ‖(l v).val • a + U + ((r v).val-(l v).val) • a‖ - ‖(l v).val • a + U‖ at hv'
    rw [windingPair_shift _ _ _ _ (hpos v).le, add_comm ((l v).val • a) U,
      Nat.cast_sub (hpos v).le] at hv'
    change (l v,r v) ∈ invPairs h A
    simp only [invPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hpos v, hdiv v, (he _ _ (hpos v)).2 hv'⟩
  have H := sum_measureReal_le_of_overlap (volume : Measure (AddCircle q)) E hm
    (worst n prior h) hb
  simpa only [hμ, measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal hq.out.le] using H

end Shellsort
