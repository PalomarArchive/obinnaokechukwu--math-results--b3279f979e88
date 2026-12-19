module

public import GraphSpectrum.Codes
public import GraphSpectrum.Compact

@[expose] public section

/-!
# Compact separation by one auxiliary graph (§8.1)

Before taking a finite subcover, replace a distinguishing graph by a power
with ratio greater than two. This fixes a uniform margin in advance. A
second common power and integer multiplicities then pay for the whole cover.
-/

namespace GraphSpectrum

/-- A disjoint union realizing all spectral sums at once. The empty sum is
the empty graph; no ordering of the summands is required. -/
theorem disjoint_sum {ι : Type*} (s : Finset ι) (A : ι → Graph) :
    ∃ Z : Graph, ∀ f ∈ spectrum, f Z = ∑ i ∈ s, f (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Graph.edgeless 0, ?_⟩
    intro f hf
    have fs : IsSpectral f := hf
    simp [fs.edgeless]
  | insert i s hi ih =>
    obtain ⟨Z,hZ⟩ := ih
    refine ⟨(A i).add Z, ?_⟩
    intro f hf
    have fs : IsSpectral f := hf
    rw [fs.add, hZ f hf, Finset.sum_insert hi]

private theorem graph_nonempty {f : Graph → ℝ} (hf : IsSpectral f) {A : Graph}
    (ha : 0 < f A) : Nonempty A.V := by
  apply Fintype.card_pos_iff.1
  have h : 0 < (A.card : ℝ) := ha.trans_le (hf.le_card A)
  exact_mod_cast h

private abbrev Test := {A : Graph // Nonempty A.V}

private theorem double_test {g h : Graph → ℝ} (hg : g ∈ minimals)
    (hh : h ∈ spectrum) (hne : h ≠ g) :
    ∃ A : Test, 2 * g A.val < h A.val := by
  have gs : IsSpectral g := hg.1
  have hs : IsSpectral h := hh
  have gap : ¬ ∀ A : Graph, h A ≤ g A := fun hle => hne (hg.2 h hh hle)
  push Not at gap
  obtain ⟨A,hA⟩ := gap
  have hn := graph_nonempty hs ((gs.nonneg A).trans_lt hA)
  have hp := gs.pos hn
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt 2 ((one_lt_div hp).2 hA)
  rw [div_pow, lt_div_iff₀ (pow_pos hp r)] at hr
  exact ⟨⟨A.power r, Graph.power_nonempty hn r⟩, by
    change 2 * g (A.power r) < h (A.power r)
    rwa [gs.power, hs.power]⟩

private theorem finite_tests {g : Graph → ℝ} (hg : g ∈ minimals)
    {K : Set (Graph → ℝ)} (hc : IsCompact K) (hs : K ⊆ spectrum) (hne : g ∉ K) :
    ∃ s : Finset Test, s.Nonempty ∧ ∀ h ∈ K, ∃ i ∈ s, 2 * g i.val < h i.val := by
  classical
  let U := fun i : Test => {h : Graph → ℝ | 2 * g i.val < h i.val}
  have hopen : ∀ i, IsOpen (U i) := fun i => isOpen_lt continuous_const (continuous_apply _)
  have cover : K ⊆ ⋃ i, U i := by
    intro h hh
    exact Set.mem_iUnion.2 (double_test hg (hs hh) (fun he => hne (he ▸ hh)))
  obtain ⟨s,hcover⟩ := hc.elim_finite_subcover U hopen cover
  let one : Test := ⟨Graph.edgeless 1, ⟨⟨0,Nat.one_pos⟩⟩⟩
  refine ⟨insert one s, Finset.insert_nonempty _ _, ?_⟩
  intro h hh
  obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.1 (hcover hh)
  exact ⟨i, Finset.mem_insert_of_mem hi, hp⟩

private theorem ceil_scale {x L : ℝ} (hx : 0 < x) (hxL : x ≤ L) :
    L ≤ (⌈L / x⌉₊ : ℝ) * x ∧ (⌈L / x⌉₊ : ℝ) * x ≤ 2 * L := by
  refine ⟨(div_le_iff₀ hx).1 (Nat.le_ceil _), ?_⟩
  have h := Nat.ceil_lt_add_one (div_nonneg (hx.le.trans hxL) hx.le)
  have h' := mul_lt_mul_of_pos_right h hx
  rw [add_mul, div_mul_cancel₀ _ hx.ne', one_mul] at h'
  linarith

/-- Separate a minimal point from *every* member of a compact set by an
arbitrarily large factor at one and the same nonempty auxiliary graph. -/
theorem minimal_separation {g : Graph → ℝ} (hg : g ∈ minimals)
    {K : Set (Graph → ℝ)} (hc : IsCompact K) (hs : K ⊆ spectrum)
    (hne : g ∉ K) {B : ℝ} (hb : 0 < B) :
    ∃ Z : Graph, Nonempty Z.V ∧ ∀ h ∈ K, B * g Z < h Z := by
  have gs : IsSpectral g := hg.1
  obtain ⟨s,hn,hcover⟩ := finite_tests hg hc hs hne
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (2 * (s.card : ℝ) * B) (show (1 : ℝ) < 2 by norm_num)
  let L := s.sup' hn (fun i => g i.val ^ r)
  let c := fun i : Test => ⌈L / (g i.val ^ r)⌉₊
  let A := fun i : Test => (i.val.power r).copies (c i)
  have hL (i) (hi : i ∈ s) : g i.val ^ r ≤ L :=
    Finset.le_sup' (fun j : Test => g j.val ^ r) hi
  have bound : ∀ i ∈ s, L ≤ g (A i) ∧ g (A i) ≤ 2 * L := by
    intro i hi
    dsimp only [A]
    rw [gs.copies, gs.power]
    exact ceil_scale (pow_pos (gs.pos i.property) r) (hL i hi)
  obtain ⟨Z,hZ⟩ := disjoint_sum s A
  obtain ⟨i,hi⟩ := hn
  have hpos := (pow_pos (gs.pos i.property) r).trans_le (hL i hi)
  have hz : 0 < g Z := by
    rw [hZ g hg.1]
    exact (hpos.trans_le (bound i hi).1).trans_le
      (Finset.single_le_sum (f := fun j => g (A j)) (fun j _ => gs.nonneg (A j)) hi)
  have hbudget : B * g Z < 2 ^ r * L := by
    rw [hZ g hg.1]
    have hsum := Finset.sum_le_card_nsmul s (fun j => g (A j)) (2*L)
      (fun j hj => (bound j hj).2)
    rw [nsmul_eq_mul] at hsum
    calc
      _ ≤ B * (s.card * (2 * L)) := mul_le_mul_of_nonneg_left hsum hb.le
      _ = 2 * (s.card : ℝ) * B * L := by ring
      _ < _ := mul_lt_mul_of_pos_right hr hpos
  refine ⟨Z, graph_nonempty gs hz, ?_⟩
  intro h hh
  have hv : IsSpectral h := hs hh
  obtain ⟨j,hj,hgap⟩ := hcover h hh
  apply hbudget.trans_le
  calc
    _ ≤ 2 ^ r * g (A j) :=
      mul_le_mul_of_nonneg_left (bound j hj).1 (pow_nonneg (by norm_num) _)
    _ ≤ h (A j) := by
      dsimp only [A]
      rw [gs.copies, gs.power, hv.copies, hv.power, mul_left_comm, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (by norm_num) (gs.nonneg _)) hgap.le r) (Nat.cast_nonneg _)
    _ ≤ h Z := by
      rw [hZ h (hs hh)]
      exact Finset.single_le_sum (f := fun k => h (A k)) (fun k _ => hv.nonneg _) hj

end GraphSpectrum
