module
public import OrdinalGraphEmbeddings.Product
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.SetTheory.Cardinal.Order
import all OrdinalGraphEmbeddings.Interface

/-! # Finite cut representations

Literal unordered coordinate cuts, their pullbacks, canonical separated
graphs, and admissible reselection of well-orders. -/

public section
universe u

namespace OrdinalGraphEmbeddings

/-- An actual unordered cut, with both sides nonempty. -/
abbrev CoordinateCut (r : ℕ) :=
  {D : Finset (Finset (Fin r)) // ∃ P : Finset (Fin r),
    P.Nonempty ∧ Pᶜ.Nonempty ∧ D = {P, Pᶜ}}

/-- A finite family of genuine unordered cuts. -/
abbrev CutFamily (r : ℕ) := Finset (CoordinateCut r)

/-- The unordered complementary pair produced by one nondegenerate side. -/
@[expose] def coordinateCutOfSide {r : ℕ} (P : Finset (Fin r)) (hP : P.Nonempty)
    (hPc : Pᶜ.Nonempty) : CoordinateCut r :=
  ⟨{P, Pᶜ}, ⟨P, hP, hPc, rfl⟩⟩

theorem coordinateCutOfSide_compl {r : ℕ} (P : Finset (Fin r))
    (hP : P.Nonempty) (hPc : Pᶜ.Nonempty) :
    coordinateCutOfSide Pᶜ hPc (by simpa only [compl_compl] using hP) =
      coordinateCutOfSide P hP hPc := by
  apply Subtype.ext
  simp only [coordinateCutOfSide, compl_compl]
  exact Finset.pair_comm _ _

theorem coordinateCut_exists_unique_avoids {r : ℕ} (D : CoordinateCut r) (mark : Fin r) :
    ∃! P : Finset (Fin r), P.Nonempty ∧ mark ∉ P ∧ D.val = {P, Pᶜ} := by
  obtain ⟨P, hP, hPc, hD⟩ := D.property
  have member (Q : Finset (Fin r)) (hQ : D.val = {Q, Qᶜ}) : Q = P ∨ Q = Pᶜ := by
    have h : Q ∈ D.val := by rw [hQ]; simp
    simpa only [hD, Finset.mem_insert, Finset.mem_singleton] using h
  by_cases hm : mark ∈ P
  · refine ⟨Pᶜ, ⟨hPc, Finset.mem_compl.not.mpr (not_not.mpr hm), ?_⟩, ?_⟩
    · rw [compl_compl, hD, Finset.pair_comm]
    · rintro Q ⟨_, hQm, hQ⟩
      exact (member Q hQ).resolve_left (fun h ↦ hQm (h.symm ▸ hm))
  · refine ⟨P, ⟨hP, hm, hD⟩, ?_⟩
    rintro Q ⟨_, hQm, hQ⟩
    exact (member Q hQ).resolve_right (fun h ↦ hQm (h.symm ▸ Finset.mem_compl.mpr hm))

/-- Exact finite preimage along a map from host to guest coordinates. -/
def coordinatePreimage {r s : ℕ} (phi : Fin s → Fin r)
    (P : Finset (Fin r)) : Finset (Fin s) :=
  Finset.univ.filter (fun i ↦ phi i ∈ P)

theorem coordinatePreimage_compl {r s : ℕ} (phi : Fin s → Fin r)
    (P : Finset (Fin r)) :
    coordinatePreimage phi Pᶜ = (coordinatePreimage phi P)ᶜ := by
  ext i
  simp [coordinatePreimage]

/-- Unordered pullback includes degenerate pairs before admissibility is checked. -/
def coordinateCutPullback {r s : ℕ} (phi : Fin s → Fin r) (D : CoordinateCut r) :
    Finset (Finset (Fin s)) :=
  D.val.image (coordinatePreimage phi)

theorem coordinateCutPullback_ofSide {r s : ℕ} (phi : Fin s → Fin r)
    (P : Finset (Fin r)) (hP : P.Nonempty) (hPc : Pᶜ.Nonempty) :
    coordinateCutPullback phi (coordinateCutOfSide P hP hPc) =
      {coordinatePreimage phi P, (coordinatePreimage phi P)ᶜ} := by
  simp [coordinateCutPullback, coordinateCutOfSide, coordinatePreimage_compl]

/-- Every true guest cut must pull back to a genuine cut in the host family. -/
@[expose] def CutAdmissible {r s : ℕ} (A : CutFamily r) (B : CutFamily s)
    (phi : Fin s → Fin r) : Prop :=
  ∀ D ∈ A, ∃ E ∈ B, E.val = coordinateCutPullback phi D

/-- Strict comparison side for ordered endpoints. -/
noncomputable def comparisonSide {r : ℕ} {V : Type u}
    (orders : Fin r → V → V → Prop) (x y : V) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter (fun i ↦ orders i x y)

/-- The unordered pair of both actual comparison sides of the endpoints. -/
noncomputable def comparisonCut {r : ℕ} {V : Type u}
    (orders : Fin r → V → V → Prop) (x y : V) : Finset (Finset (Fin r)) :=
  {comparisonSide orders x y, comparisonSide orders y x}

theorem comparisonCut_swap {r : ℕ} {V : Type u}
    (orders : Fin r → V → V → Prop) (x y : V) :
    comparisonCut orders y x = comparisonCut orders x y := by
  exact Finset.pair_comm _ _

/-- The actual C(A) witness: true well-orders whose every graph edge uses an A-cut. -/
structure CutRepresentation {r : ℕ} {V : Type u} (G : SimpleGraph V) (A : CutFamily r) where
  orders : Fin r → V → V → Prop
  wellOrdered : ∀ i, IsWellOrder V (orders i)
  realizes : ∀ {x y}, G.Adj x y → ∃ D ∈ A, D.val = comparisonCut orders x y

abbrev InCutClass {r : ℕ} {V : Type u} (G : SimpleGraph V) (A : CutFamily r) : Prop :=
  Nonempty (CutRepresentation G A)

/-- Exact separated adjacency for U_A on an ordered base. -/
def separatedCutAdj {r : ℕ} {X : Type u} [LinearOrder X] (A : CutFamily r)
    (x y : IncreasingTuple X r) : Prop :=
  Separated x y ∧
    ∃ D ∈ A, D.val = comparisonCut (fun i a b ↦ a i < b i) x y

theorem separatedCutAdj_symm {r : ℕ} {X : Type u} [LinearOrder X] (A : CutFamily r) :
    Std.Symm (separatedCutAdj (X := X) A) := by
  constructor
  intro x y h
  obtain ⟨hsep, D, hD, hcut⟩ := h
  refine ⟨⟨fun i ↦ (hsep.1 i).symm, ?_⟩, D, hD, ?_⟩
  · intro i j hij
    simpa only [max_comm (y i) (x i), min_comm (y j) (x j)] using hsep.2 i j hij
  · exact hcut.trans (comparisonCut_swap _ _ _).symm

theorem separatedCutAdj_loopless {r : ℕ} {X : Type u} [LinearOrder X]
    (hr : 1 ≤ r) (A : CutFamily r) : Std.Irrefl (separatedCutAdj (X := X) A) := by
  constructor
  intro x h
  exact h.1.1 ⟨0, by omega⟩ rfl

/-- Literal canonical separated graph U_A with ground order X. -/
def separatedCutGraph {r : ℕ} {X : Type u} [LinearOrder X]
    (hr : 1 ≤ r) (A : CutFamily r) : SimpleGraph (IncreasingTuple X r) where
  Adj := separatedCutAdj A
  symm := separatedCutAdj_symm A
  loopless := separatedCutAdj_loopless hr A

/-- One common fixed well-order resolves only equality in a coordinate. -/
def coordinateTiedOrder {r : ℕ} {X : Type u} [LinearOrder X]
    (i : Fin r) (x y : IncreasingTuple X r) : Prop :=
  x i < y i ∨ (x i = y i ∧ WellOrderingRel x y)

theorem coordinateTiedOrder_isWellOrder {r : ℕ} {X : Type u} [LinearOrder X]
    [WellFoundedLT X] (i : Fin r) : IsWellOrder (IncreasingTuple X r) (coordinateTiedOrder i) := by
  refine { trichotomous := ?_, wf := ?_ }
  · intro x y hxy hyx
    rcases lt_trichotomy (x i) (y i) with h | h | h
    · exact (hxy (Or.inl h)).elim
    · rcases trichotomous_of WellOrderingRel x y with hf | he | hb
      · exact (hxy (Or.inr ⟨h, hf⟩)).elim
      · exact he
      · exact (hyx (Or.inr ⟨h.symm, hb⟩)).elim
    · exact (hyx (Or.inl h)).elim
  · let f (x : IncreasingTuple X r) := (x i, x)
    have lexwf : WellFounded (Prod.Lex ((· < ·) : X → X → Prop)
        (WellOrderingRel (α := IncreasingTuple X r))) :=
      WellFounded.prod_lex wellFounded_lt IsWellOrder.wf
    exact (InvImage.wf f lexwf).mono (fun _ _ h ↦ Prod.lex_def.mpr h)

private theorem comparisonSide_mem {r : ℕ} {V : Type u}
    (orders : Fin r → V → V → Prop) (x y : V) (i : Fin r) :
    i ∈ comparisonSide orders x y ↔ orders i x y := by
  classical
  unfold comparisonSide
  exact ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem separatedCutGraph_inCutClass {r : ℕ} {X : Type u} [LinearOrder X] [WellFoundedLT X]
    (hr : 1 ≤ r) (A : CutFamily r) : InCutClass (separatedCutGraph (X := X) hr A) A := by
  refine ⟨⟨coordinateTiedOrder, coordinateTiedOrder_isWellOrder, ?_⟩⟩
  intro x y he
  obtain ⟨hsep, D, hD, hc⟩ := he
  have forward : comparisonSide coordinateTiedOrder x y =
      comparisonSide (fun i a b ↦ a i < b i) x y := by
    ext i
    simp [comparisonSide_mem, coordinateTiedOrder, hsep.1 i]
  have backward : comparisonSide coordinateTiedOrder y x =
      comparisonSide (fun i a b ↦ a i < b i) y x := by
    ext i
    simp [comparisonSide_mem, coordinateTiedOrder, (hsep.1 i).symm]
  exact ⟨D, hD, by simpa only [comparisonCut, forward, backward] using hc⟩

/-- Admissible maps reselect genuine guest well-orders, proving one-colour inclusion sufficiency. -/
theorem inCutClass_of_admissible {r s : ℕ} {V : Type u} {G : SimpleGraph V}
    {A : CutFamily r} {B : CutFamily s} {phi : Fin s → Fin r}
    (hA : InCutClass G A) (hphi : CutAdmissible A B phi) :
    InCutClass G B := by
  classical
  obtain ⟨repr⟩ := hA
  refine ⟨⟨fun k ↦ repr.orders (phi k), fun k ↦ repr.wellOrdered (phi k), ?_⟩⟩
  intro x y he
  obtain ⟨D, hD, hDcut⟩ := repr.realizes he
  obtain ⟨E, hE, hEcut⟩ := hphi D hD
  have side (a b : V) : coordinatePreimage phi (comparisonSide repr.orders a b) =
      comparisonSide (fun k ↦ repr.orders (phi k)) a b := by
    ext k
    simp [coordinatePreimage, comparisonSide, Finset.mem_filter]
  refine ⟨E, hE, hEcut.trans ?_⟩
  simp [coordinateCutPullback, hDcut, comparisonCut, side]

end OrdinalGraphEmbeddings
