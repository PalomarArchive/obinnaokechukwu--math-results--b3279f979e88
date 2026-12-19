module

public import Shellsort.CircleWave

@[expose] public section

/-! # A short fiber on a circle has measure at most one
Pairwise distances strictly less than one do not imply that all labels lie
in a single unit arc. The signed-coordinate folding argument does not assume this.
-/

open MeasureTheory Set
namespace Shellsort

private theorem folded_length_le_one (F : Set ℝ) (hm : MeasurableSet F)
    (hs : ∀ x ∈ F, |x| < 1) (hskip : ∀ x ∈ F, x+1 ∉ F) : volume F ≤ 1 := by
  let L := F ∩ Iio 0
  let R := F ∩ Ici 0
  let A := (fun x : ℝ => -1 + x) ⁻¹' L
  have mR : MeasurableSet R := hm.inter measurableSet_Ici
  have mL : MeasurableSet L := hm.inter measurableSet_Iio
  have hu : F = L ∪ R := by
    ext x; simp only [L,R,mem_union,mem_inter_iff,mem_Iio,mem_Ici]; grind
  have hd : Disjoint L R := Set.disjoint_left.2 fun x hl hr => (show x < 0 from hl.2).not_ge hr.2
  have hd' : Disjoint A R := by
    apply Set.disjoint_left.2
    intro y hy hy'
    have hL : -1+y ∈ F := hy.1
    have hnot := hskip _ hL
    have : (-1+y)+1 = y := by ring
    rw [this] at hnot; exact hnot hy'.1
  have hsub : A ∪ R ⊆ Ico (0:ℝ) 1 := by
    intro x hx
    rcases hx with h | h
    · have H := abs_lt.1 (hs _ h.1)
      have H' : -1+x < 0 := h.2
      exact ⟨by linarith, by linarith⟩
    · exact ⟨h.2, (abs_lt.1 (hs _ h.1)).2⟩
  calc
    volume F = volume L + volume R := by rw [hu, measure_union hd mR]
    _ = volume A + volume R := by rw [show volume A = volume L from measure_preimage_add volume _ L]
    _ = volume (A ∪ R) := (measure_union hd' mR).symm
    _ ≤ volume (Ico (0:ℝ) 1) := measure_mono hsub
    _ = 1 := by simp

/-- The geometric fiber bound in Proposition 5, on an arbitrary real circumference T≥2. -/
theorem volume_short_fiber {T : ℝ} [hT : Fact (0<T)] (hT2 : 2 ≤ T)
    (E : Set (AddCircle T)) (hm : MeasurableSet E)
    (hd : ∀ x ∈ E, ∀ y ∈ E, ‖x-y‖ < 1) : volume E ≤ 1 := by
  rcases E.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  let V := (fun u => x+u) ⁻¹' E
  have mv : MeasurableSet V := hm.preimage (measurable_const.add measurable_id)
  let F := (((↑) : ℝ → AddCircle T) ⁻¹' V) ∩ Ioc (-(T/2)) (-(T/2)+T)
  have mf : MeasurableSet F := (mv.preimage AddCircle.measurable_mk').inter measurableSet_Ioc
  have hvol : volume E = volume F :=
    (measure_preimage_add volume x E).symm.trans
    (AddCircle.add_projection_respects_measure T (-(T/2)) mv)
  rw [hvol]
  apply folded_length_le_one _ mf
  · intro r hr
    have HE : x+(r : AddCircle T) ∈ E := hr.1
    have H := hd _ HE _ hx
    rw [add_sub_cancel_left] at H
    have hl : -(T/2) < r := hr.2.1
    have hr' : r ≤ -(T/2)+T := hr.2.2
    have hn : ‖(r : AddCircle T)‖ = |r| := (AddCircle.norm_coe_eq_abs_iff _ hT.out.ne').2 (by
      rw [abs_of_pos hT.out,abs_le]; constructor <;> linarith)
    rwa [hn] at H
  · intro r hr hr'
    have H := hd _ hr'.1 _ hr.1
    change ‖(x + ((r+1 : ℝ) : AddCircle T)) - (x + (r : AddCircle T))‖ < 1 at H
    rw [AddCircle.coe_add, add_sub_add_left_eq_sub, add_sub_cancel_left] at H
    have hn : ‖((1:ℝ) : AddCircle T)‖ = |(1:ℝ)| := (AddCircle.norm_coe_eq_abs_iff _ hT.out.ne').2 (by
      rw [abs_one,abs_of_pos hT.out]; linarith)
    rw [hn, abs_one] at H; exact H.false

end Shellsort
