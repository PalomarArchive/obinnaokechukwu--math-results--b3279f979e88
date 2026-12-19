module

public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic

@[expose] public section

/-! # The circular crossing law (Lemma 3)
Mathlib's norm on `AddCircle q` is distance to the nearest period.
Its Haar measure has total mass `q`. The positive plateau belongs to the event.
-/

open Set MeasureTheory
namespace Shellsort
namespace CircleWave

variable {q : ℝ} [hq : Fact (0 < q)]

/-- The shifts that lift distance from the origin by at least the threshold. -/
def event (t : AddCircle q) (z : ℝ) : Set (AddCircle q) :=
  {u | z ≤ ‖u + t‖ - ‖u‖}

omit hq in
theorem measurableSet_event (t : AddCircle q) (z : ℝ) : MeasurableSet (event t z) :=
  (isClosed_le continuous_const (((continuous_id.add continuous_const).norm).sub
    continuous_id.norm)).measurableSet

private lemma norm_center {x : ℝ} (hl : -(q/2) ≤ x) (hr : x ≤ q/2) :
    ‖(x : AddCircle q)‖ = |x| := by
  apply (AddCircle.norm_coe_eq_abs_iff q hq.out.ne').2
  rw [abs_of_pos hq.out, abs_le]
  exact ⟨hl,hr⟩

/-- Exact event on a full period for a positive signed representative. -/
theorem superlevel_iff {u d z : ℝ} (hl : -(q/2) ≤ u) (hr : u ≤ q/2)
    (hz : 0 < z) (hzd : z ≤ d) (hd : d ≤ q/2) :
    (z ≤ ‖((u+d : ℝ) : AddCircle q)‖ - ‖(u : AddCircle q)‖) ↔
      (z-d)/2 ≤ u ∧ u ≤ (q-d-z)/2 := by
  have hd0 : 0 < d := hz.trans_le hzd
  rw [norm_center hl hr]
  by_cases h : u+d ≤ q/2
  · rw [norm_center (by linarith) h]
    rcases le_or_gt (u+d) 0 with h1 | h1
    · rw [abs_of_nonpos h1, abs_of_nonpos (by linarith : u ≤ 0)]
      constructor <;> intro e <;> grind
    · rw [abs_of_pos h1]
      rcases le_or_gt u 0 with h2 | h2
      · rw [abs_of_nonpos h2]
        constructor
        · intro _; constructor <;> linarith
        · rintro ⟨hu, _⟩; linarith
      · rw [abs_of_pos h2]
        constructor
        · intro e; constructor <;> linarith
        · intro e; linarith
  · have he : ((u+d : ℝ) : AddCircle q) = ((u+d-q : ℝ) : AddCircle q) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [he, norm_center (by linarith) (by linarith), abs_of_nonpos (by linarith : u+d-q ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ u)]
    constructor
    · intro e; constructor <;> linarith
    · rintro ⟨_, hu⟩; linarith

/-- Unnormalized Haar length in the positive representative case. -/
theorem volume_event_pos {d z : ℝ} (hz : 0 < z) (hzd : z ≤ d) (hd : d ≤ q/2) :
    volume (event (d : AddCircle q) z) = ENNReal.ofReal (q/2-z) := by
  rw [AddCircle.add_projection_respects_measure q (-(q/2)) (measurableSet_event _ _)]
  have I : (QuotientAddGroup.mk ⁻¹' event (d : AddCircle q) z ∩ Ioc (-(q/2)) (-(q/2)+q)) =
      Icc ((z-d)/2) ((q-d-z)/2) := by
    ext u
    change ((z ≤ ‖(u : AddCircle q) + (d : AddCircle q)‖ - ‖(u : AddCircle q)‖) ∧
      -(q/2) < u ∧ u ≤ -(q/2)+q) ↔ _
    rw [← AddCircle.coe_add]
    constructor
    · rintro ⟨he, h₁, h₂⟩
      exact (superlevel_iff h₁.le (by linarith) hz hzd hd).1 he
    · rintro ⟨h₁, h₂⟩
      have hl : -(q/2) < u := by linarith [hq.out]
      have hr : u ≤ q/2 := by linarith
      exact ⟨(superlevel_iff hl.le hr hz hzd hd).2 ⟨h₁,h₂⟩, hl, by linarith⟩
  rw [I, Real.volume_Icc]
  congr 1; ring

/-- Haar length of the crossing event for every direction, including a displacement
of half a period. Reflection is applied to the whole shift, not just its norm. -/
theorem volume_event {t : AddCircle q} {z : ℝ} (hz : 0 < z) (ht : z ≤ ‖t‖) :
    volume (event t z) = ENNReal.ofReal (q/2-z) := by
  let a := AddCircle.equivIoc q (-(q/2)) t
  let r : ℝ := a
  have hrt : (r : AddCircle q) = t := AddCircle.coe_equivIoc
  have hl : -(q/2) < r := a.property.1
  have hr : r ≤ q/2 := by have H := a.property.2; change r ≤ -(q/2)+q at H; linarith
  have hn : ‖t‖ = |r| := hrt ▸ norm_center hl.le hr
  by_cases h : 0 ≤ r
  · rw [← hrt]; apply volume_event_pos hz _ hr
    simpa [hn, abs_of_nonneg h] using ht
  · have hneg : 0 < -r := by linarith
    have he : event t z = (fun x : AddCircle q => -x) ⁻¹' event ((-r : ℝ) : AddCircle q) z := by
      ext x
      change (z ≤ ‖x+t‖ - ‖x‖) ↔ (z ≤ ‖-x+((-r : ℝ) : AddCircle q)‖ - ‖-x‖)
      rw [AddCircle.coe_neg, hrt, ← neg_add, norm_neg, norm_neg]
    rw [he, Measure.measure_preimage_neg]
    apply volume_event_pos hz _ (by linarith : -r ≤ q/2)
    simpa [hn, abs_of_neg (lt_of_not_ge h)] using ht

/-- Lemma 3 in probability units: the normalized Haar probability of
a weak crossing is exactly one half minus the threshold in periods. -/
theorem probability_event {t : AddCircle q} {z : ℝ} (hz : 0 < z) (ht : z ≤ ‖t‖) :
    volume.real (event t z) / volume.real (Set.univ : Set (AddCircle q)) = 1/2-z/q := by
  have h := AddCircle.norm_le_half_period q (x:=t) hq.out.ne'
  rw [abs_of_pos hq.out] at h
  rw [measureReal_def, measureReal_def, volume_event hz ht, AddCircle.measure_univ,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hq.out.le]
  field_simp [hq.out.ne']

end CircleWave
end Shellsort
