module

public import GraphSpectrum.Duality.Separation
public import Mathlib.Analysis.Convex.KreinMilman

@[expose] public section

/-!
# Forcing multiplication by normalized translates (Appendix A)

Intersect the directed family of compact images. The same argument with a
closed fibre makes every translate surjective on that intersection. The
Krein–Milman lemma supplies an extreme point without requiring convexity.
-/

noncomputable section
namespace GraphSpectrum.Duality
variable {R : Type*} [CommSemiring R] {r : R → R → Prop}

private theorem OrderData.one_ne_zero (d : OrderData r) : (1 : R) ≠ 0 := by
  intro h
  exact d.proper (h ▸ d.refl 1)

private theorem OrderData.mul_ne_zero (d : OrderData r) {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  have hxy := d.mul (d.unit y hy) x
  rw [mul_one] at hxy
  intro h
  rw [h] at hxy
  exact d.proper (d.trans (d.unit x hx) hxy)

private theorem OrderData.add_one_ne_zero (d : OrderData r) (x : R) : 1 + x ≠ 0 := by
  have h := d.add (d.refl 1) (d.bot x)
  rw [add_zero] at h
  intro he
  rw [he] at h
  exact d.proper h

private theorem state_pos (d : OrderData r) {f : R → ℝ} (hf : f ∈ states r) {x : R}
    (hx : x ≠ 0) : 0 < f x := by
  have h := hf.2.2 _ _ (d.unit x hx)
  rw [hf.1] at h
  exact zero_lt_one.trans_le h

private def translate (t : R) (f : R → ℝ) (x : R) : ℝ := f (t*x) / f t

private theorem translate_mem (d : OrderData r) {t : R} (ht : t ≠ 0)
    {f : R → ℝ} (hf : f ∈ states r) : translate t f ∈ states r := by
  have h := state_pos d hf ht
  refine ⟨by simp [translate, h.ne'], ?_, ?_⟩
  · intro x y
    simp only [translate, mul_add, hf.2.1, add_div]
  · intro x y hxy
    exact div_le_div_of_nonneg_right (hf.2.2 _ _ (d.mul hxy t)) h.le

private theorem translate_continuous (d : OrderData r) {t : R} (ht : t ≠ 0) :
    ContinuousOn (translate t) (states r) := by
  apply continuousOn_pi.2
  intro x
  have coord (u : R) : ContinuousOn (fun f : R → ℝ => f u) (states r) :=
    (continuous_apply u).continuousOn
  exact (coord (t*x)).div (coord t) (fun _ hf => (state_pos d hf ht).ne')

private theorem translate_comp (d : OrderData r) {f : R → ℝ} (hf : f ∈ states r)
    {t : R} (ht : t ≠ 0) (s : R) :
    translate s (translate t f) = translate (s*t) f := by
  ext x
  simp only [translate, div_div_div_cancel_right₀ (state_pos d hf ht).ne',
    ← mul_assoc, mul_comm t s]

private abbrev Index (R : Type*) [CommSemiring R] := {x : R // x ≠ 0}

private def images (r : R → R → Prop) (t : Index R) := translate t.val '' states r

private def core (r : R → R → Prop) := ⋂ t, images r t

private theorem images_subset (d : OrderData r) (t : Index R) : images r t ⊆ states r := by
  rintro _ ⟨f,hf,rfl⟩
  exact translate_mem d t.property hf

private theorem core_subset (d : OrderData r) : core r ⊆ states r :=
  (Set.iInter_subset (images r) ⟨1,d.one_ne_zero⟩).trans (images_subset d _)

private theorem images_compact (d : OrderData r) (t : Index R) : IsCompact (images r t) :=
  (separate d).2.image_of_continuousOn (translate_continuous d t.property)

private theorem images_directed (d : OrderData r) : Directed (· ⊇ ·) (images r) := by
  intro s t
  refine ⟨⟨s.val*t.val,d.mul_ne_zero s.property t.property⟩, ?_, ?_⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact ⟨_, translate_mem d t.property hf, translate_comp d hf t.property s.val⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact ⟨_, translate_mem d s.property hf, by
      rw [translate_comp d hf s.property t.val, mul_comm]⟩

private theorem core_nonempty_compact (d : OrderData r) : (core r).Nonempty ∧ IsCompact (core r) := by
  let _ : Nonempty (Index R) := ⟨⟨1,d.one_ne_zero⟩⟩
  have closed := fun t => (images_compact d t).isClosed
  exact ⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (images r)
    (images_directed d) (fun t => (separate d).1.image (translate t.val)) (images_compact d) closed,
    (separate d).2.of_isClosed_subset (isClosed_iInter closed) (core_subset d)⟩

private theorem core_translate (d : OrderData r) {t : R} (ht : t ≠ 0)
    {f : R → ℝ} (hf : f ∈ core r) : translate t f ∈ core r := by
  apply Set.mem_iInter.2
  intro s
  obtain ⟨g,hg,rfl⟩ := Set.mem_iInter.1 hf s
  exact ⟨_, translate_mem d ht hg, by
    rw [translate_comp d hg ht, translate_comp d hg s.property, mul_comm]⟩

/-- Imposing the additional fibre condition gives a preimage that still
lies in every translate. -/
private theorem core_onto (d : OrderData r) {t : R} (ht : t ≠ 0)
    {f : R → ℝ} (hf : f ∈ core r) : ∃ g ∈ core r, translate t g = f := by
  let _ : Nonempty (Index R) := ⟨⟨1,d.one_ne_zero⟩⟩
  let F := fun s : Index R => images r s ∩ translate t ⁻¹' {f}
  have directed : Directed (· ⊇ ·) F := by
    intro s u
    obtain ⟨w,h₁,h₂⟩ := images_directed d s u
    exact ⟨w, Set.inter_subset_inter_left _ h₁, Set.inter_subset_inter_left _ h₂⟩
  have ne : ∀ s, (F s).Nonempty := by
    intro s
    obtain ⟨g,hg,h⟩ := Set.mem_iInter.1 hf ⟨t*s.val,d.mul_ne_zero ht s.property⟩
    exact ⟨translate s.val g, ⟨g,hg,rfl⟩, (translate_comp d hg s.property t).trans h⟩
  have closed : ∀ s, IsClosed (F s) := fun s =>
    ((translate_continuous d ht).mono (images_subset d s)).preimage_isClosed_of_isClosed
      (images_compact d s).isClosed isClosed_singleton
  have comp : ∀ s, IsCompact (F s) := fun s =>
    (images_compact d s).of_isClosed_subset (closed s) Set.inter_subset_left
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F directed ne comp closed
  exact ⟨g, Set.mem_iInter.2 (fun s => (Set.mem_iInter.1 hg s).1),
    (Set.mem_iInter.1 hg ⟨1,d.one_ne_zero⟩).2⟩

private theorem translate_segment (d : OrderData r) {g : R → ℝ} (hg : g ∈ states r)
    {t : R} (ht : t ≠ 0) : translate (1+t) g ∈ openSegment ℝ g (translate t g) := by
  have h := state_pos d hg ht
  have h' : 0 < 1 + g t := add_pos zero_lt_one h
  refine ⟨1 / (1 + g t), g t / (1 + g t), div_pos zero_lt_one h', div_pos h h',
    by rw [← add_div, div_self h'.ne'], ?_⟩
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, translate, add_mul, one_mul, hg.2.1, hg.1]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, mul_div_cancel₀ _ h.ne', add_div]

/-- The extreme point of the simultaneous image is a common fixed point,
hence is multiplicative on every pair. -/
theorem spectral (d : OrderData r) :
    ∃ f ∈ states r, ∀ x y, f (x * y) = f x * f y := by
  obtain ⟨hne,hc⟩ := core_nonempty_compact d
  obtain ⟨f,he⟩ := hc.extremePoints_nonempty hne
  obtain ⟨hf,hex⟩ := mem_extremePoints.1 he
  have hfs := core_subset d hf
  refine ⟨f, hfs, ?_⟩
  intro t x
  by_cases ht : t = 0
  · have hzero : f 0 = 0 := by simpa using state_nat hfs 0
    simp [ht, hzero]
  obtain ⟨g,hg,hgf⟩ := core_onto d (d.add_one_ne_zero t) hf
  have hseg := translate_segment d (core_subset d hg) ht
  rw [hgf] at hseg
  obtain ⟨h₁,h₂⟩ := hex g hg _ (core_translate d ht hg) hseg
  rw [h₁] at h₂
  exact ((div_eq_iff (state_pos d hfs ht).ne').1 (congrFun h₂ x)).trans (mul_comm _ _)

end GraphSpectrum.Duality
