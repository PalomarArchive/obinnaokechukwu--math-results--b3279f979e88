module
public import OrdinalGraphEmbeddings.FiniteCuts
public import Mathlib.Data.Set.Card
import all OrdinalGraphEmbeddings.DecisiveCoordinates
import all OrdinalGraphEmbeddings.SeparatedOrderGeometry
import all OrdinalGraphEmbeddings.Product
import all OrdinalGraphEmbeddings.FiniteCuts

public section
universe u v w

namespace OrdinalGraphEmbeddings

/-- Edge colourings are on actual unordered edges. -/
abbrev EdgeColoring {V : Type u} (G : SimpleGraph V) (Q : Type w) := G.edgeSet → Q

/-- Map an actual unordered edge along the weak copy's underlying graph homomorphism. -/
def weakCopyEdge {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : WeakEmbedding G H) : G.edgeSet → H.edgeSet :=
  f.val.mapEdgeSet

/-- The exact finite subpalette condition on all mapped guest edges. -/
def WeakCopyUsesAtMost {V : Type u} {W : Type v} {Q : Type w}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (color : EdgeColoring H Q) (f : WeakEmbedding G H) (d : ℕ) : Prop :=
  ∃ palette : Finset Q, palette.card ≤ d ∧ ∀ e : G.edgeSet, color (weakCopyEdge f e) ∈ palette

theorem weakCopyUsesAtMost_iff_encard {V : Type u} {W : Type v} {Q : Type w}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (color : EdgeColoring H Q) (f : WeakEmbedding G H) (d : ℕ) :
    WeakCopyUsesAtMost color f d ↔
      (Set.range (fun e ↦ color (weakCopyEdge f e))).encard ≤ d := by
  constructor
  · rintro ⟨palette, hcard, hmem⟩
    have hsub : Set.range (fun e ↦ color (weakCopyEdge f e)) ⊆ (palette : Set Q) := by
      rintro q ⟨e, rfl⟩
      exact hmem e
    exact (Set.encard_mono hsub).trans (by simpa using hcard)
  · intro h
    have hf := Set.finite_of_encard_le_coe h
    refine ⟨hf.toFinset, ?_, ?_⟩
    · rw [hf.encard_eq_coe_toFinset_card] at h
      exact_mod_cast h
    · intro e
      exact hf.mem_toFinset.mpr ⟨e, rfl⟩

/-- The comparison cut is a well-defined function of an actual unordered pair. -/
noncomputable def sym2ComparisonCut {r : ℕ} {V : Type u}
    (orders : Fin r → V → V → Prop) : Sym2 V → Finset (Finset (Fin r)) :=
  Sym2.lift ⟨comparisonCut orders, fun x y ↦ (comparisonCut_swap orders x y).symm⟩

theorem sym2ComparisonCut_represented {r : ℕ} {V : Type u}
    {G : SimpleGraph V} {B : CutFamily r} (rep : CutRepresentation G B) (e : G.edgeSet) :
    ∃ D : {D // D ∈ B}, D.val.val = sym2ComparisonCut rep.orders e.val := by
  obtain ⟨e, he⟩ := e
  revert he
  refine e.inductionOn (fun x y he ↦ ?_)
  obtain ⟨D, hD, hcut⟩ := rep.realizes (x := x) (y := y) he
  exact ⟨⟨D, hD⟩, hcut⟩

/-- Each edge of a represented host has one genuine unordered cut in the family. -/
noncomputable def representedEdgeCut {r : ℕ} {V : Type u}
    {G : SimpleGraph V} {B : CutFamily r} (rep : CutRepresentation G B) (e : G.edgeSet) :
    {D // D ∈ B} :=
  (sym2ComparisonCut_represented rep e).choose

theorem representedEdgeCut_val {r : ℕ} {V : Type u}
    {G : SimpleGraph V} {B : CutFamily r} (rep : CutRepresentation G B) (e : G.edgeSet) :
    (representedEdgeCut rep e).val.val = sym2ComparisonCut rep.orders e.val := by
  exact (sym2ComparisonCut_represented rep e).choose_spec

private theorem pullback_wellOrder {V : Type u} {W : Type v}
    {R : W → W → Prop} (hR : IsWellOrder W R) (f : V ↪ W) :
    IsWellOrder V (fun x y ↦ R (f x) (f y)) := by
  let _ : IsWellOrder W R := hR
  refine { trichotomous := ?_, wf := InvImage.wf f hR.wf }
  intro x y hxy hyx
  rcases trichotomous_of R (f x) (f y) with h | h | h
  · exact (hxy h).elim
  · exact f.injective h
  · exact (hyx h).elim

/-- Pull back all well-orders along an actual weak graph copy. -/
theorem inCutClass_of_weakEmbedding {r : ℕ} {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {B : CutFamily r}
    (f : WeakEmbedding G H) (hH : InCutClass H B) : InCutClass G B := by
  obtain ⟨repr⟩ := hH
  let fe : V ↪ W := ⟨f.val, f.property⟩
  refine ⟨⟨fun i x y ↦ repr.orders i (f.val x) (f.val y),
    fun i ↦ pullback_wellOrder (repr.wellOrdered i) fe, ?_⟩⟩
  intro x y he
  exact repr.realizes (f.val.map_adj he)

/-- The finite table condition of Theorem 4, on arbitrary palettes. -/
def CutTableCondition {r s : ℕ} (A : CutFamily r) (B : CutFamily s) (Q : Type w) (d : ℕ) : Prop :=
  ∀ c : {D // D ∈ B} → Q, ∃ phi : Fin s → Fin r, CutAdmissible A B phi ∧
    ∃ palette : Finset Q, palette.card ≤ d ∧
      ∀ (D : {D // D ∈ A}) (E : {E // E ∈ B}),
        E.val.val = coordinateCutPullback phi D.val → c E ∈ palette

/-- Necessity in Theorem 4 with the genuine natural separated single guest. -/
theorem cutTableCondition_of_singleGuest {r s d : ℕ} (hr : 1 ≤ r)
    {A : CutFamily r} {B : CutFamily s} {W : Type v} {Q : Type w}
    (H : SimpleGraph W) (hH : InCutClass H B)
    (hForce : ∀ color : EdgeColoring H Q,
      ∃ f : WeakEmbedding (separatedCutGraph (X := ℕ) hr A) H, WeakCopyUsesAtMost color f d) :
    CutTableCondition A B Q d := by
  classical
  intro c
  obtain ⟨repr⟩ := hH
  let color : EdgeColoring H Q := fun e ↦ c (representedEdgeCut repr e)
  obtain ⟨f, palette, hcard, hpalette⟩ := hForce color
  let orders (i : Fin s) (x y : IncreasingTuple ℕ r) : Prop :=
    repr.orders i (f.val x) (f.val y)
  let fe : IncreasingTuple ℕ r ↪ W := ⟨f.val, f.property⟩
  obtain ⟨M, hM, phi, hphi⟩ := separated_wellOrders_decisiveCoordinates hr orders
    (fun i ↦ pullback_wellOrder (repr.wellOrdered i) fe)
  let _ : Infinite M := Set.infinite_coe_iff.mpr hM
  let m := Nat.orderEmbeddingOfSet M
  have hm (n : ℕ) : m n ∈ M := (Nat.orderEmbeddingOfSet_range M) ▸ ⟨n, rfl⟩
  have findEdge (D : {D // D ∈ A}) :
      ∃ E : {E // E ∈ B}, E.val.val = coordinateCutPullback phi D.val ∧ c E ∈ palette := by
    obtain ⟨P, hP, hPc, hPcut⟩ := D.val.property
    let profile (i : Fin r) : Bool := decide (i ∈ P)
    let full : Fin r → Bool := fun _ ↦ true
    let x := profileTripleTuple m profile full 0
    let y := profileTripleTuple m profile full 1
    obtain ⟨hxy, _, _, hpattern⟩ := profileTripleTuple_patterns m profile full
    have hmem : tuplePairIn M x y := fun _ ↦ ⟨hm _, hm _⟩
    obtain ⟨hyx, _⟩ := separated_profile_swap hxy
    have hmem' : tuplePairIn M y x := fun i ↦ ⟨(hmem i).2, (hmem i).1⟩
    have forward (i : Fin r) : x i < y i ↔ i ∈ P := by
      simpa only [profile, decide_eq_true_eq] using (hpattern i).1
    have reverse (i : Fin r) : y i < x i ↔ i ∈ Pᶜ := by
      rw [Finset.mem_compl, ← forward i]
      exact ⟨fun h ↦ not_lt_of_gt h, fun h ↦ lt_of_le_of_ne (le_of_not_gt h) (hxy.1 i).symm⟩
    have gside₁ : comparisonSide (fun i (a b : IncreasingTuple ℕ r) ↦ a i < b i) x y = P := by
      ext i
      exact (comparisonSide_mem _ _ _ _).trans (forward i)
    have gside₂ : comparisonSide (fun i (a b : IncreasingTuple ℕ r) ↦ a i < b i) y x = Pᶜ := by
      ext i
      exact (comparisonSide_mem _ _ _ _).trans (reverse i)
    have hAdj : (separatedCutGraph (X := ℕ) hr A).Adj x y := by
      refine ⟨hxy, D.val, D.property, ?_⟩
      rw [hPcut]
      exact congrArg₂ (fun a b : Finset (Fin r) ↦ ({a,b} : Finset (Finset (Fin r)))) gside₁.symm gside₂.symm
    let e : (separatedCutGraph (X := ℕ) hr A).edgeSet := ⟨s(x,y), hAdj⟩
    let E := representedEdgeCut repr (weakCopyEdge f e)
    have hside₁ : comparisonSide repr.orders (f.val x) (f.val y) = coordinatePreimage phi P := by
      ext i
      rw [comparisonSide_mem]
      have hh := (hphi i x y hxy hmem).trans (forward (phi i))
      exact hh.trans (by simp [coordinatePreimage])
    have hside₂ : comparisonSide repr.orders (f.val y) (f.val x) = coordinatePreimage phi Pᶜ := by
      ext i
      rw [comparisonSide_mem]
      have hh := (hphi i y x hyx hmem').trans (reverse (phi i))
      exact hh.trans (by simp [coordinatePreimage])
    refine ⟨E, ?_, hpalette e⟩
    rw [representedEdgeCut_val]
    change comparisonCut repr.orders (f.val x) (f.val y) = coordinateCutPullback phi D.val
    simp [comparisonCut, hside₁, hside₂, coordinateCutPullback, hPcut]
  refine ⟨phi, ?_, palette, hcard, ?_⟩
  · intro D hD
    obtain ⟨E, he, _⟩ := findEdge ⟨D,hD⟩
    exact ⟨E.val, E.property, he⟩
  · intro D E he
    obtain ⟨E', he', hmem⟩ := findEdge D
    have eq : E = E' := Subtype.ext (Subtype.ext (he.trans he'.symm))
    exact eq.symm ▸ hmem

/-- One-colour class inclusion is exactly the existence of an admissible map. -/
theorem cutClassInclusion_iff_admissible {r s : ℕ} (hr : 1 ≤ r)
    {A : CutFamily r} {B : CutFamily s} :
    (∀ (V : Type u) (G : SimpleGraph V), InCutClass G A → InCutClass G B) ↔
      ∃ phi : Fin s → Fin r, CutAdmissible A B phi := by
  constructor
  · intro inclusion
    let U := separatedCutGraph (X := ℕ) hr A
    let V := ULift.{u} (IncreasingTuple ℕ r)
    let H : SimpleGraph V := U.comap ULift.down
    let down : WeakEmbedding H U := ⟨⟨ULift.down, fun h ↦ h⟩, ULift.down_injective⟩
    let up : WeakEmbedding U H := ⟨⟨ULift.up, fun h ↦ h⟩, ULift.up_injective⟩
    have hA : InCutClass U A := separatedCutGraph_inCutClass hr A
    have hB : InCutClass H B := inclusion V H (inCutClass_of_weakEmbedding down hA)
    have hforce (color : EdgeColoring H Unit) : ∃ f : WeakEmbedding U H, WeakCopyUsesAtMost color f 1 :=
      ⟨up, {()}, by simp, fun e ↦ by simp⟩
    obtain ⟨phi, hphi, _⟩ := (cutTableCondition_of_singleGuest hr H hB hforce) (fun _ ↦ ())
    exact ⟨phi, hphi⟩
  · rintro ⟨phi, hphi⟩ V G hA
    exact inCutClass_of_admissible hA hphi

end OrdinalGraphEmbeddings
