module
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.OrderIsoNat

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

/-! # Shared ordinal product and arc definitions

These are the objects in the selected hierarchy statements. -/

public section
open scoped Ordinal BigOperators Topology
open Filter Topology
universe u v w

namespace OrdinalGraphEmbeddings

/-- The vertices of T_r(α): every coordinate is an ordinal strictly below α. -/
abbrev ProductVertex (r : ℕ) (α : Ordinal.{u}) := Fin r → Set.Iio α

theorem ordinalProductAdj_symm (r : ℕ) (α : Ordinal.{u}) :
    Std.Symm (fun x y : ProductVertex r α ↦ ∃ i j : Fin r, x i < y i ∧ y j < x j) :=
  ⟨fun _x _y h ↦ h.elim (fun i hi ↦ hi.elim (fun j hj ↦ ⟨j, i, hj.2, hj.1⟩))⟩

theorem ordinalProductAdj_loopless (r : ℕ) (α : Ordinal.{u}) :
    Std.Irrefl (fun x y : ProductVertex r α ↦ ∃ i j : Fin r, x i < y i ∧ y j < x j) :=
  ⟨fun x h ↦ h.elim (fun i hi ↦ hi.elim (fun _j hj ↦ (lt_irrefl (x i)) hj.1))⟩

/-- Actual incomparability graph of the finite ordinal product. -/
def ordinalProductGraph (r : ℕ) (α : Ordinal.{u}) : SimpleGraph (ProductVertex r α) where
  Adj x y := ∃ i j : Fin r, x i < y i ∧ y j < x j
  symm := ordinalProductAdj_symm r α
  loopless := ordinalProductAdj_loopless r α

/-- Strictly increasing r-tuples, with their actual coordinates. -/
abbrev IncreasingTuple (X : Type u) [orderX : LinearOrder X] (r : ℕ) := Fin r ↪o X

/-- Pointwise disagreement and the exact consecutive-block inequalities. -/
def Separated {X : Type u} [orderX : LinearOrder X] {r : ℕ} (x y : IncreasingTuple X r) : Prop :=
  (∀ k : Fin r, x k ≠ y k) ∧
    ∀ i j : Fin r, j.val = i.val + 1 → max (x i) (y i) < min (x j) (y j)

/-- The directed step decreasing exactly the designated coordinate. -/
def DirectedDrop {r : ℕ} (i : Fin r) (x y : IncreasingTuple ℕ r) : Prop :=
  Separated x y ∧ y i < x i ∧ ∀ k : Fin r, k ≠ i → x k < y k

/-- Actual ordered source arcs, carrying their uniquely determined coordinate type. -/
structure DirectedArc (r : ℕ) where
  source : IncreasingTuple ℕ r
  target : IncreasingTuple ℕ r
  drop : Fin r
  isDrop : DirectedDrop drop source target

/-- Consecutive arcs of an infinite walk meet, with no vertex-distinctness condition. -/
def NoInfiniteMonochromaticWalk {r : ℕ} {C : Type w} (color : DirectedArc r → C) : Prop :=
  ∀ arcs : ℕ → DirectedArc r,
    (∀ n, (arcs n).target = (arcs (n+1)).source) →
      ¬ ∃ c : C, ∀ n, color (arcs n) = c

theorem infiniteRamsey {C : Type u} [Finite C] (k : ℕ) (S : Set ℕ) (hS : S.Infinite)
    (color : {B : Finset ℕ // B.card = k} → C) :
    ∃ M : Set ℕ, M ⊆ S ∧ M.Infinite ∧ ∃ q : C,
      ∀ (B : Finset ℕ) (hB : B.card = k), (↑B : Set ℕ) ⊆ M → color ⟨B, hB⟩ = q := by
  sorry

theorem infiniteRamseyOn {C : Type u} [Finite C] (k : ℕ) (S : Set ℕ) (hS : S.Infinite)
    (color : {B : Finset ℕ // B.card = k ∧ (↑B : Set ℕ) ⊆ S} → C) :
    ∃ (M : Set ℕ) (hMS : M ⊆ S), M.Infinite ∧ ∃ q : C,
      ∀ (B : Finset ℕ) (hB : B.card = k) (hBM : (↑B : Set ℕ) ⊆ M),
        color ⟨B, hB, (@LE.le.trans (Set ℕ)
          (@PartialOrder.toPreorder (Set ℕ) (@ConditionallyCompletePartialOrderSup.toPartialOrder (Set ℕ)
            (@ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup (Set ℕ)
              (@ConditionallyCompleteLattice.toConditionallyCompletePartialOrder (Set ℕ)
                (@CompleteLattice.toConditionallyCompleteLattice (Set ℕ)
                  (@CompleteBooleanAlgebra.toCompleteLattice (Set ℕ)
                    (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra (Set ℕ) (@Set.instCompleteAtomicBooleanAlgebra ℕ))))))))
          _ _ _ hBM hMS)⟩ = q := by
  sorry

theorem arcColor_count_lower {r s : ℕ} (hr : 2 ≤ r)
    (color : DirectedArc r → Fin s) (h : NoInfiniteMonochromaticWalk color) :
    r ≤ s := by
  sorry

theorem arcColor_noInfiniteWalk_iff {r s : ℕ} (hr : 2 ≤ r) :
    (∃ color : DirectedArc r → Fin s, NoInfiniteMonochromaticWalk color) ↔ r ≤ s := by
  sorry

theorem ordinalProductHom_dimension_le {r s : ℕ} {α : Ordinal.{u}} {β : Ordinal.{v}}
    (hr : 2 ≤ r) (hα : Ordinal.omega0 ≤ α)
    (f : ordinalProductGraph r α →g ordinalProductGraph s β) : r ≤ s := by
  sorry

theorem ordinalProductHom_exists_iff (r s : ℕ) (hr : 2 ≤ r) (_hs : 1 ≤ s)
    (α : Ordinal.{u}) (hα : Ordinal.omega0 ≤ α) :
    (∃ β : Ordinal.{u}, Nonempty (ordinalProductGraph r α →g ordinalProductGraph s β)) ↔
      r ≤ s := by
  sorry

theorem ordinalOmegaThree_noTwoHom (β : Ordinal.{v}) :
    ¬ Nonempty (ordinalProductGraph 3 (Ordinal.omega0 : Ordinal.{u}) →g
      ordinalProductGraph 2 β) := by
  sorry


/-! ## Literal weak subgraph, well-order and cut classes -/

abbrev WeakEmbedding {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) :=
  {f : G →g H // Function.Injective f}

theorem ordinalProductHom_dimension_le_positive {r s : ℕ}
    {α : Ordinal.{u}} {β : Ordinal.{v}} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hα : Ordinal.omega0 ≤ α) (f : ordinalProductGraph r α →g ordinalProductGraph s β) :
    r ≤ s := by
  sorry

theorem ordinalProductHom_exists_iff_positive (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (α : Ordinal.{u}) (hα : Ordinal.omega0 ≤ α) :
    (∃ β : Ordinal.{u}, Nonempty (ordinalProductGraph r α →g ordinalProductGraph s β)) ↔
      r ≤ s := by
  sorry

def tuplePairIn {r : ℕ} (M : Set ℕ) (x y : IncreasingTuple ℕ r) : Prop :=
  ∀ k, x k ∈ M ∧ y k ∈ M

theorem separated_wellOrders_decisiveCoordinates {r s : ℕ} (hr : 1 ≤ r)
    (orders : Fin s → IncreasingTuple ℕ r → IncreasingTuple ℕ r → Prop)
    (hOrders : ∀ j : Fin s, IsWellOrder (IncreasingTuple ℕ r) (orders j)) :
    ∃ M : Set ℕ, M.Infinite ∧ ∃ phi : Fin s → Fin r,
      ∀ (j : Fin s) (x y : IncreasingTuple ℕ r), Separated x y → tuplePairIn M x y →
        (orders j x y ↔ x (phi j) < y (phi j)) := by
  sorry

abbrev CoordinateCut (r : ℕ) :=
  {D : Finset (Finset (Fin r)) // ∃ P : Finset (Fin r),
    P.Nonempty ∧ Pᶜ.Nonempty ∧ D = {P, Pᶜ}}

abbrev CutFamily (r : ℕ) := Finset (CoordinateCut r)

@[expose] def coordinateCutOfSide {r : ℕ} (P : Finset (Fin r)) (hP : P.Nonempty)
    (hPc : Pᶜ.Nonempty) : CoordinateCut r :=
  ⟨{P, Pᶜ}, ⟨P, hP, hPc, rfl⟩⟩

def coordinatePreimage {r s : ℕ} (phi : Fin s → Fin r)
    (P : Finset (Fin r)) : Finset (Fin s) :=
  Finset.univ.filter (fun i ↦ phi i ∈ P)

def coordinateCutPullback {r s : ℕ} (phi : Fin s → Fin r) (D : CoordinateCut r) :
    Finset (Finset (Fin s)) :=
  D.val.image (coordinatePreimage phi)

@[expose] def CutAdmissible {r s : ℕ} (A : CutFamily r) (B : CutFamily s)
    (phi : Fin s → Fin r) : Prop :=
  ∀ D ∈ A, ∃ E ∈ B, E.val = coordinateCutPullback phi D

noncomputable def comparisonSide {r : ℕ} {V : Type u}
    (orders : Fin r → V → V → Prop) (x y : V) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter (fun i ↦ orders i x y)

noncomputable def comparisonCut {r : ℕ} {V : Type u}
    (orders : Fin r → V → V → Prop) (x y : V) : Finset (Finset (Fin r)) :=
  {comparisonSide orders x y, comparisonSide orders y x}

structure CutRepresentation {r : ℕ} {V : Type u} (G : SimpleGraph V) (A : CutFamily r) where
  orders : Fin r → V → V → Prop
  wellOrdered : ∀ i, IsWellOrder V (orders i)
  realizes : ∀ {x y}, G.Adj x y → ∃ D ∈ A, D.val = comparisonCut orders x y

abbrev InCutClass {r : ℕ} {V : Type u} (G : SimpleGraph V) (A : CutFamily r) : Prop :=
  Nonempty (CutRepresentation G A)

def separatedCutAdj {r : ℕ} {X : Type u} [LinearOrder X] (A : CutFamily r)
    (x y : IncreasingTuple X r) : Prop :=
  Separated x y ∧
    ∃ D ∈ A, D.val = comparisonCut (fun i a b ↦ a i < b i) x y

theorem separatedCutAdj_symm {r : ℕ} {X : Type u} [LinearOrder X] (A : CutFamily r) :
    Std.Symm (separatedCutAdj (X := X) A) := by
  sorry

theorem separatedCutAdj_loopless {r : ℕ} {X : Type u} [LinearOrder X]
    (hr : 1 ≤ r) (A : CutFamily r) : Std.Irrefl (separatedCutAdj (X := X) A) := by
  sorry

def separatedCutGraph {r : ℕ} {X : Type u} [LinearOrder X]
    (hr : 1 ≤ r) (A : CutFamily r) : SimpleGraph (IncreasingTuple X r) where
  Adj := separatedCutAdj A
  symm := separatedCutAdj_symm A
  loopless := separatedCutAdj_loopless hr A

abbrev EdgeColoring {V : Type u} (G : SimpleGraph V) (Q : Type w) := G.edgeSet → Q

def weakCopyEdge {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : WeakEmbedding G H) : G.edgeSet → H.edgeSet :=
  f.val.mapEdgeSet

def WeakCopyUsesAtMost {V : Type u} {W : Type v} {Q : Type w}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (color : EdgeColoring H Q) (f : WeakEmbedding G H) (d : ℕ) : Prop :=
  ∃ palette : Finset Q, palette.card ≤ d ∧ ∀ e : G.edgeSet, color (weakCopyEdge f e) ∈ palette

def CutTableCondition {r s : ℕ} (A : CutFamily r) (B : CutFamily s) (Q : Type w) (d : ℕ) : Prop :=
  ∀ c : {D // D ∈ B} → Q, ∃ phi : Fin s → Fin r, CutAdmissible A B phi ∧
    ∃ palette : Finset Q, palette.card ≤ d ∧
      ∀ (D : {D // D ∈ A}) (E : {E // E ∈ B}),
        E.val.val = coordinateCutPullback phi D.val → c E ∈ palette

def CutForces {V : Type u} {s : ℕ} (G : SimpleGraph V) (B : CutFamily s)
    (Q : Type w) (d : ℕ) : Prop :=
  ∃ (W : Type v) (H : SimpleGraph W), InCutClass H B ∧
    ∀ color : EdgeColoring H Q, ∃ e : WeakEmbedding G H, WeakCopyUsesAtMost color e d

def CutClassForces {r s : ℕ} (A : CutFamily r) (B : CutFamily s)
    (Q : Type w) (d : ℕ) : Prop :=
  ∀ (V : Type u) (G : SimpleGraph V), InCutClass G A →
    CutForces.{u,v,w} G B Q d

theorem cutFamily_positive {r : ℕ} {A : CutFamily r} (hA : A.Nonempty) : 1≤r := by
  sorry

theorem erdosRado (k : ℕ) (hk : 0<k) (L : Type u) [Nonempty L] (γ : Ordinal.{u}) :
    ∃ θ : Ordinal.{u}, ∀ color : {B : Finset (Set.Iio θ) // B.card=k} → L,
      ∃ f : Set.Iio γ ↪o Set.Iio θ, ∃ q : L,
        ∀ (B : Finset (Set.Iio θ)) (hB : B.card=k),
          (↑B : Set (Set.Iio θ)) ⊆ Set.range f → color ⟨B,hB⟩=q := by
  sorry

theorem cutForcingCriterion {r s d : ℕ} {A : CutFamily r} {B : CutFamily s}
    {Q : Type w} [Nonempty Q] (hA : A.Nonempty) (hB : B.Nonempty) (_hd : 0<d) :
    let hr := cutFamily_positive hA
    (CutClassForces.{u,(max u w)+1,w} A B Q d ↔
      CutForces.{0,(max u w)+1,w} (separatedCutGraph (X:=ℕ) hr A) B Q d) ∧
    (CutForces.{0,(max u w)+1,w} (separatedCutGraph (X:=ℕ) hr A) B Q d ↔
      CutTableCondition A B Q d) := by
  sorry

theorem cutClassInclusion_iff_admissible_nonempty {r s : ℕ}
    {A : CutFamily r} {B : CutFamily s} (hA : A.Nonempty) (_hB : B.Nonempty) :
    (∀ (V : Type u) (G : SimpleGraph V), InCutClass G A → InCutClass G B) ↔
      ∃ φ : Fin s → Fin r,CutAdmissible A B φ := by
  sorry

@[expose] noncomputable def fullCoordinateCuts (r : ℕ) : CutFamily r := by
  classical
  letI := Fintype.ofFinite (CoordinateCut r)
  exact Finset.univ

theorem inFullCutClass_iff_exists_ordinalProductWeakEmbedding {r : ℕ} (hr : 2 ≤ r)
    {V : Type u} (G : SimpleGraph V) :
    InCutClass G (fullCoordinateCuts r) ↔
      ∃ α : Ordinal.{u}, Nonempty (WeakEmbedding G (ordinalProductGraph r α)) := by
  sorry

/-! ## Finite-unions numbers and exact forcing palettes -/

abbrev NonemptySubsets (n : ℕ) := {A : Finset (Fin n) // A.Nonempty}

def DisjointNonemptyBlocks {n k : ℕ} (B : Fin k → Finset (Fin n)) : Prop :=
  (∀ i, (B i).Nonempty) ∧ Pairwise (fun i j => Disjoint (B i) (B j))

theorem blockUnion_nonempty {n k : ℕ} {B : Fin k → Finset (Fin n)}
    (hB : DisjointNonemptyBlocks B) {I : Finset (Fin k)} (hI : I.Nonempty) :
    (I.biUnion B).Nonempty := by
  sorry

def FiniteUnionsProperty (k q n : ℕ) : Prop :=
  ∀ color : NonemptySubsets n → Fin q,
    ∃ (B : Fin k → Finset (Fin n)) (hB : DisjointNonemptyBlocks B) (c : Fin q),
      ∀ (I : Finset (Fin k)) (hI : I.Nonempty),
        color ⟨I.biUnion B, blockUnion_nonempty hB hI⟩ = c

theorem finiteUnionsProperty_exists (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    ∃ n : ℕ, FiniteUnionsProperty k q n := by
  sorry

noncomputable def finiteUnionsNumber (k q : ℕ) (hk : 0 < k) (hq : 0 < q) : ℕ := by
  classical
  exact Nat.find (finiteUnionsProperty_exists k q hk hq)

theorem finiteUnionsProperty_iff (k q n : ℕ) (hk : 0 < k) (hq : 0 < q) :
    FiniteUnionsProperty k q n ↔ finiteUnionsNumber k q hk hq ≤ n := by
  sorry

theorem finiteUnionsNumber_two_two : finiteUnionsNumber 2 2 (by decide) (by decide) = 5 := by
  sorry

@[expose] noncomputable def cutPullbackMap {r s : ℕ} {A : CutFamily r} {B : CutFamily s}
    (φ : Fin s → Fin r) (hφ : CutAdmissible A B φ) :
    {D // D ∈ A} → {D // D ∈ B} :=
  fun D => ⟨Classical.choose (hφ D.val D.property),
    (Classical.choose_spec (hφ D.val D.property)).1⟩

noncomputable def selfCutImage {r : ℕ} (A : CutFamily r) (φ : Fin r → Fin r)
    (hφ : CutAdmissible A A φ) : Finset {D // D ∈ A} := by
  classical
  exact Finset.univ.image (cutPullbackMap φ hφ)

theorem selfCutImage_exists {r : ℕ} (A : CutFamily r) :
    ∃ p, ∃ φ : Fin r → Fin r, ∃ hφ : CutAdmissible A A φ,
      (selfCutImage A φ hφ).card = p := by
  sorry

noncomputable def selfCutMinimum {r : ℕ} (A : CutFamily r) : ℕ := by
  classical
  exact Nat.find (selfCutImage_exists A)

def AlwaysSeparated {r : ℕ} (A : CutFamily r) (i j : Fin r) : Prop :=
  ∀ D ∈ A, ∀ P ∈ D.val, (i ∈ P ↔ j ∉ P)

theorem selfCutTableCondition_iff {r q d : ℕ} (A : CutFamily r) (hq : 0 < q) :
    CutTableCondition A A (Fin q) d ↔ min q (selfCutMinimum A) ≤ d := by
  sorry

theorem selfCutMinimum_eq_one_iff {r : ℕ} {A : CutFamily r} (hA : A.Nonempty) :
    selfCutMinimum A = 1 ↔ ∃ i j : Fin r, AlwaysSeparated A i j := by
  sorry

theorem alwaysSeparated_cutClass_iff {r : ℕ} {A : CutFamily r} (hA : A.Nonempty)
    {i j : Fin r} (hij : AlwaysSeparated A i j) {V : Type*} (G : SimpleGraph V) :
    InCutClass G A ↔ InCutClass G (fullCoordinateCuts 2) := by
  sorry

theorem fullCoordinateCuts_card (n : ℕ) :
    (fullCoordinateCuts (n+1)).card = 2^n - 1 := by
  sorry

def OrdinalForces {V : Type u} (G : SimpleGraph V) (s : ℕ) (Q : Type w) (d : ℕ) : Prop :=
  ∃ (W : Type v) (H : SimpleGraph W) (β : Ordinal.{v}),
    Nonempty (WeakEmbedding H (ordinalProductGraph s β)) ∧
    ∀ color : EdgeColoring H Q, ∃ e : WeakEmbedding G H, WeakCopyUsesAtMost color e d

theorem ordinalOmegaHost_threshold (k q n : ℕ) (hk : 0 < k) (hq : 0 < q) :
    OrdinalForces.{1,2,0} (ordinalProductGraph (k+1) (Ordinal.omega0 : Ordinal.{0}))
      (n+1) (Fin q) 1 ↔ 1 + finiteUnionsNumber k q hk hq ≤ n+1 := by
  sorry

theorem ordinalClassHost_threshold (k q n : ℕ) (hk : 0 < k) (hq : 0 < q)
    (hs : 2 ≤ n+1) :
    (∀ (V : Type u) (G : SimpleGraph V), InCutClass G (fullCoordinateCuts (k+1)) →
      OrdinalForces.{u,u+1,0} G (n+1) (Fin q) 1) ↔
      1 + finiteUnionsNumber k q hk hq ≤ n+1 := by
  sorry

theorem ordinalOmegaThree_twoColorHost_threshold (n : ℕ) :
    OrdinalForces.{1,2,0} (ordinalProductGraph 3 (Ordinal.omega0 : Ordinal.{0}))
      (n+1) (Fin 2) 1 ↔ 6 ≤ n+1 := by
  sorry

theorem selfCutClassForces_finitePalette {r d : ℕ} {A : CutFamily r} (hA : A.Nonempty)
    (Q : Type w) [Fintype Q] [Nonempty Q] :
    CutClassForces.{u,(max u w)+1,w} A A Q d ↔
      min (Fintype.card Q) (selfCutMinimum A) ≤ d := by
  sorry

theorem selfCutClassForces_infinitePalette {r d : ℕ} {A : CutFamily r} (hA : A.Nonempty)
    (Q : Type w) [Infinite Q] :
    CutClassForces.{u,(max u w)+1,w} A A Q d ↔ selfCutMinimum A ≤ d := by
  sorry

theorem selfCutClassForces_twoColor_iff {r : ℕ} {A : CutFamily r} (hA : A.Nonempty) :
    CutClassForces.{u,u+1,0} A A (Fin 2) 1 ↔
      ∃ i j : Fin r, AlwaysSeparated A i j := by
  sorry

theorem ordinal_two_unrestricted {V : Type u} {G : SimpleGraph V}
    (hG : InCutClass G (fullCoordinateCuts 2)) (Q : Type w) [Nonempty Q] :
    OrdinalForces.{u,(max u w)+1,w} G 2 Q 1 := by
  sorry

theorem ordinal_fixedDimension_twoColor_failure {r : ℕ} (hr : 3 ≤ r) :
    ¬ OrdinalForces.{1,v,0} (ordinalProductGraph r (Ordinal.omega0 : Ordinal.{0})) r (Fin 2) 1 := by
  sorry

theorem ordinal_union_arbitraryFinitePalette {r : ℕ} (hr : 2 ≤ r)
    {V : Type u} {G : SimpleGraph V} (hG : InCutClass G (fullCoordinateCuts r))
    (Q : Type w) [Fintype Q] [Nonempty Q] :
    ∃ s : ℕ, 2 ≤ s ∧ OrdinalForces.{u,(max u w)+1,w} G s Q 1 := by
  sorry

theorem ordinal_union_countablePalette_failure {s : ℕ} (hs : 2 ≤ s) :
    ¬ OrdinalForces.{1,v,0} (ordinalProductGraph 3 (Ordinal.omega0 : Ordinal.{0})) s ℕ 1 := by
  sorry

theorem ordinalOmegaForces_largePalette {r s d : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    {Q : Type w} [Nonempty Q] (e : {D // D ∈ fullCoordinateCuts s} ↪ Q) :
    OrdinalForces.{1,(max 1 w)+1,w} (ordinalProductGraph r (Ordinal.omega0 : Ordinal.{0}))
        s Q d ↔ (fullCoordinateCuts r).card ≤ d := by
  sorry

@[expose] def C₁ : CoordinateCut 4 :=
  coordinateCutOfSide {0} (by decide) (by decide)

@[expose] def C₂ : CoordinateCut 4 :=
  coordinateCutOfSide {1} (by decide) (by decide)

@[expose] def C₃ : CoordinateCut 4 :=
  coordinateCutOfSide {2} (by decide) (by decide)

@[expose] def C₄ : CoordinateCut 4 :=
  coordinateCutOfSide {0,3} (by decide) (by decide)

def fourCutExample : CutFamily 4 := {C₁,C₂,C₃,C₄}

theorem fourCutExample_card : fourCutExample.card = 4 := by
  sorry

theorem fourCutExample_minimum : selfCutMinimum fourCutExample = 3 := by
  sorry

/-! ## Integral and fractional repeated-comparison dimension -/
section Integral
variable {V : Type u} [Fintype V] [DecidableEq V]

def IntegralCover (H : Finset (Finset V)) (b : ℕ) (m : V → ℕ) : Prop :=
  ∀ S ∈ H, b ≤ ∑ i ∈ S, m i

noncomputable def tau_b (H : Finset (Finset V)) (b : ℕ) : ℕ :=
  sInf {t | ∃ m : V → ℕ, IntegralCover H b m ∧ ∑ i, m i=t}

end Integral

def cutSides {r : ℕ} (A : CutFamily r) : Finset (Finset (Fin r)) :=
  A.biUnion Subtype.val

structure RepeatedRepresentation {V : Type u} (G : SimpleGraph V) (b s : ℕ) where
  orders : Fin s → V → V → Prop
  wellOrdered : ∀ i, IsWellOrder V (orders i)
  compares : ∀ {x y}, G.Adj x y → b ≤ (comparisonSide orders x y).card

noncomputable def D_b {V : Type u} (G : SimpleGraph V) (b : ℕ) : ℕ∞ :=
  sInf {t | ∃ s : ℕ, Nonempty (RepeatedRepresentation G b s) ∧ t=(s:ℕ∞)}

theorem repeated_cut_maximum_with_edge {r : ℕ} (hr : 1≤r) (A : CutFamily r)
    (hA : A.Nonempty) (b : ℕ) :
    (∀ {V : Type u} (G : SimpleGraph V), InCutClass G A →
      G.edgeSet.Nonempty → D_b G b≤(tau_b (cutSides A) b:ℕ∞)) ∧
    InCutClass (separatedCutGraph (X:=ℕ) hr A) A ∧
    (separatedCutGraph (X:=ℕ) hr A).edgeSet.Nonempty ∧
    D_b (separatedCutGraph (X:=ℕ) hr A) b=(tau_b (cutSides A) b:ℕ∞) := by
  sorry

theorem ordinalProduct_D_b {r : ℕ} {α : Ordinal.{u}} (hr : 2≤r)
    (hα : Ordinal.omega0≤α) (b : ℕ) : D_b (ordinalProductGraph r α) b=(b*r:ℕ) := by
  sorry

theorem repeated_comparison_iff_deletion {V : Type u} (G : SimpleGraph V)
    {b s : ℕ} (hb : 1≤b) (orders : Fin s→V→V→Prop) :
    (∀ {x y},G.Adj x y → b≤(comparisonSide orders x y).card) ↔
      ∀ {x y},G.Adj x y → ∀ deleted : Finset (Fin s),deleted.card≤b-1 →
        (comparisonSide orders x y \ deleted).Nonempty := by
  sorry

/-- The first old coordinate is outside the new singleton anchor. -/
theorem anchorCut_zero_not_mem_last {n : ℕ} (hn : 0<n) :
    (Fin.castSucc (⟨0,hn⟩ : Fin n)) ∉ ({Fin.last n} : Finset (Fin (n+1))) := by
  sorry

@[expose] def anchorCut {n : ℕ} (hn : 0<n) : CoordinateCut (n+1) :=
  coordinateCutOfSide {Fin.last n} (by simp)
    ⟨Fin.castSucc ⟨0,hn⟩,Finset.mem_compl.mpr (anchorCut_zero_not_mem_last hn)⟩

@[expose] def anchorMemberCut {n : ℕ} (E : Finset (Fin n)) (hE : E.Nonempty) :
    CoordinateCut (n+1) :=
  coordinateCutOfSide (E.map Fin.castSuccEmb) hE.map
    ⟨Fin.last n,by
      apply Finset.mem_compl.mpr
      rintro hm
      obtain ⟨i,_,he⟩ := Finset.mem_map.mp hm
      exact Fin.castSucc_ne_last i he⟩

@[expose] def anchorCutFamily {n : ℕ} (H : Finset (Finset (Fin n))) (hn : 0<n)
    (hH : ∀ E∈H,E.Nonempty) : CutFamily (n+1) :=
  insert (anchorCut hn) (H.attach.image (fun E=>anchorMemberCut E.val (hH E.val E.property)))

noncomputable def transversalNumber {V : Type u} (H : Finset (Finset V))
    [DecidableEq V] : ℕ :=
  sInf {t | ∃ S : Finset V,(∀ E∈H,(E∩S).Nonempty) ∧ S.card=t}

/-- Positivity proof field for the anchored graph dimension. -/
theorem anchor_graph_D_b_positive_coordinates {n : ℕ} (_hn : 0<n) :
    1≤n+1 := by
  sorry

theorem anchor_graph_D_b {n : ℕ} (H : Finset (Finset (Fin n))) (hn : 0<n)
    (hNE : H.Nonempty) (hH : ∀ E∈H,E.Nonempty) (b : ℕ) :
    D_b (separatedCutGraph (X:=ℕ) (anchor_graph_D_b_positive_coordinates hn) (anchorCutFamily H hn hH)) b =
      (b+tau_b H b:ℕ) := by
  sorry

theorem tau_one_eq_transversal {V : Type u} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (hH : ∀ E∈H,E.Nonempty) :
    tau_b H 1=transversalNumber H := by
  sorry

section Fractional
variable {V : Type u} [Fintype V] [DecidableEq V]

def FractionalCover (H : Finset (Finset V)) (w : V→ℝ) : Prop :=
  (∀ i,0≤w i) ∧ ∀ S∈H,1≤∑ i∈S,w i

noncomputable def tauStar (H : Finset (Finset V)) : ℝ :=
  sInf {t | ∃ w : V→ℝ, FractionalCover H w ∧ ∑ i,w i=t}

omit [DecidableEq V] in
theorem tauStar_attained (H : Finset (Finset V)) (hH : ∀ S∈H,S.Nonempty) :
    ∃ w : V→ℝ,FractionalCover H w ∧ (∀ i,w i≤1) ∧ ∑ i,w i=tauStar H := by
  sorry

omit [DecidableEq V] in
theorem tau_b_ratio_bounds (H : Finset (Finset V)) (hH : ∀ S∈H,S.Nonempty)
    {b : ℕ} (hb : 0<b) :
    tauStar H≤(tau_b H b:ℝ)/(b:ℝ) ∧
      (tau_b H b:ℝ)/(b:ℝ)≤tauStar H+Fintype.card V/(b:ℝ) := by
  sorry

omit [DecidableEq V] in
theorem tau_b_div_tendsto (H : Finset (Finset V)) (hH : ∀ S∈H,S.Nonempty) :
    Tendsto (fun b : ℕ=>(tau_b H b:ℝ)/(b:ℝ)) atTop (𝓝 (tauStar H)) := by
  sorry

end Fractional

/-- Positivity proof field for the ratio-bound graph, retaining
the original implicit multiplicity index. -/
theorem anchor_graph_ratio_bounds_positive_coordinates {n : ℕ} (_hn : 0<n)
    {_b : ℕ} : 1≤n+1 := by
  sorry

theorem anchor_graph_ratio_bounds {n : ℕ} (H : Finset (Finset (Fin n)))
    (hn : 0<n) (hNE : H.Nonempty) (hH : ∀ S∈H,S.Nonempty) {b : ℕ} (hb : 0<b) :
    let G := separatedCutGraph (X:=ℕ)
      (@anchor_graph_ratio_bounds_positive_coordinates n hn b) (anchorCutFamily H hn hH)
    1+tauStar H≤((D_b G b).toNat:ℝ)/(b:ℝ) ∧
      ((D_b G b).toNat:ℝ)/(b:ℝ)≤1+tauStar H+n/(b:ℝ) := by
  sorry

/-- Positivity proof field for the ratio-limit graph. -/
theorem anchor_graph_ratio_tendsto_positive_coordinates {n : ℕ} (_hn : 0<n) :
    1≤n+1 := by
  sorry

theorem anchor_graph_ratio_tendsto {n : ℕ} (H : Finset (Finset (Fin n)))
    (hn : 0<n) (hNE : H.Nonempty) (hH : ∀ S∈H,S.Nonempty) :
    let G := separatedCutGraph (X:=ℕ) (anchor_graph_ratio_tendsto_positive_coordinates hn) (anchorCutFamily H hn hH)
    Tendsto (fun b : ℕ=>((D_b G b).toNat:ℝ)/(b:ℝ)) atTop (𝓝 (1+tauStar H)) := by
  sorry

/-! ## Literal tensor sides, limiting rates, and examples -/
namespace TensorCovering

section Rectangles
variable {V : Type*} [Fintype V] [DecidableEq V]

def rectangle {n : ℕ} (S : Fin n → Finset V) : Finset (Fin n → V) :=
  Fintype.piFinset S

def rectangles (H : Finset (Finset V)) (n : ℕ) : Finset (Finset (Fin n→V)) :=
  (Fintype.piFinset (fun _ : Fin n => H)).image rectangle

omit [Fintype V] in
theorem rectangles_nonempty_edges {H : Finset (Finset V)} (hH : ∀ S∈H,S.Nonempty) (n : ℕ) :
    ∀ R∈rectangles H n,R.Nonempty := by
  sorry

end Rectangles

end TensorCovering
theorem cutSides_nonempty_members {r : ℕ} (A : CutFamily r) :
    ∀ S∈cutSides A,S.Nonempty := by
  sorry

namespace TensorCovering

@[expose] def tensorIndex (r n : ℕ) : (Fin n→Fin r) ≃ Fin (r^n) :=
  (⟨fun x j=>x j.rev,fun x j=>x j.rev,by intro x;funext j;simp,
      by intro x;funext j;simp⟩ : (Fin n→Fin r) ≃ (Fin n→Fin r)).trans finFunctionFinEquiv

@[expose] def indexedSide {r n : ℕ} (R : Finset (Fin n→Fin r)) : Finset (Fin (r^n)) :=
  R.map (tensorIndex r n).toEmbedding

theorem indexedSide_nonempty {r n : ℕ} {R : Finset (Fin n→Fin r)}
    (hR : R.Nonempty) : (indexedSide R).Nonempty := by
  sorry

theorem indexedSide_complement_nonempty {r n : ℕ} {A : CutFamily r} (hn : 0<n)
    {R : Finset (Fin n→Fin r)} (hR : R∈rectangles (cutSides A) n) :
    (indexedSide R)ᶜ.Nonempty := by
  sorry

/-- An attached rectangular side is nonempty. This is the explicit
proof field used in the literal tensor cut. -/
theorem tensorCuts_side_nonempty {r : ℕ} (A : CutFamily r) (n : ℕ)
    (R : ↥(rectangles (cutSides A) n)) :
    (indexedSide R.val).Nonempty := by
  sorry

@[expose] def tensorCuts {r : ℕ} (A : CutFamily r) (n : ℕ) (hn : 0<n) : CutFamily (r^n) :=
  (rectangles (cutSides A) n).attach.image (fun R=>
    coordinateCutOfSide (indexedSide R.val)
      (tensorCuts_side_nonempty A n R)
      (indexedSide_complement_nonempty hn R.property))

def tensorMap {r s n : ℕ} (phi : Fin s→Fin r) : Fin (s^n)→Fin (r^n) :=
  fun x=>tensorIndex r n (fun j=>phi ((tensorIndex s n).symm x j))

@[expose] noncomputable def tensorDimension {r : ℕ} (A : CutFamily r) (n : ℕ) : ℕ :=
  if hn : 0<n then tau_b (cutSides (tensorCuts A n hn)) 1 else 1

theorem tensor_class_inclusion {r s n : ℕ} (hr : 1≤r) {A : CutFamily r} {B : CutFamily s}
    (hn : 0<n) (h : ∀ (X : Type u) (G : SimpleGraph X),InCutClass G A→InCutClass G B) :
    ∀ (X : Type u) (G : SimpleGraph X),InCutClass G (tensorCuts A n hn)→InCutClass G (tensorCuts B n hn) := by
  sorry

theorem tensor_one_exact {r : ℕ} (A : CutFamily r) (hn : 0<1) :
    ∀ D : CoordinateCut (r^1),D∈tensorCuts A 1 hn ↔
      ∃ E∈A,D.val=coordinateCutPullback (fun x : Fin (r^1)=>Fin.cast (pow_one r) x) E := by
  sorry

theorem tensor_rate_bounds {r n : ℕ} (A : CutFamily r) (hA : A.Nonempty) (hn : 0<n) :
    (tauStar (cutSides A))^n≤(tau_b (cutSides (tensorCuts A n hn)) 1 : ℝ) ∧
      tau_b (cutSides (tensorCuts A n hn)) 1≤
        ⌈(tauStar (cutSides A))^n*(1+n*Real.log (cutSides A).card)⌉₊ := by
  sorry

theorem tensorGraph_D_one {r n : ℕ} (A : CutFamily r) (hr : 1≤r) (hn : 0<n) :
    D_b (separatedCutGraph (X:=ℕ) (Nat.one_le_pow n r hr) (tensorCuts A n hn)) 1=
      (tensorDimension A n : ℕ∞) := by
  sorry

theorem tensor_two_limits {r : ℕ} (hr : 1≤r) (A : CutFamily r) (hA : A.Nonempty) :
    Tendsto (fun n : ℕ=>(tensorDimension A n : ℝ)^((1:ℝ)/n)) atTop (𝓝 (tauStar (cutSides A))) ∧
    Tendsto (fun b : ℕ=>((D_b (separatedCutGraph (X:=ℕ) hr A) b).toNat : ℝ)/(b:ℝ))
      atTop (𝓝 (tauStar (cutSides A))) := by
  sorry

end TensorCovering
namespace TensorExamples
open TensorCovering

def uniformFamily (N k : ℕ) : Finset (Finset (Fin N)) :=
  Finset.univ.powersetCard k

theorem uniform_member_nonempty {N k : ℕ} (hk : 0<k) :
    ∀ S∈uniformFamily N k,S.Nonempty := by
  sorry

@[expose] noncomputable def balancedCuts (k : ℕ) : CutFamily (2*k) := by
  classical
  exact (fullCoordinateCuts (2*k)).filter (fun D ↦ ∀ S∈D.val,S.card=k)

theorem odd_uniform_values {k : ℕ} (hk : 0<k) :
    tau_b (uniformFamily (2*k-1) k) 1=k ∧
      tauStar (uniformFamily (2*k-1) k)=(2*(k:ℝ)-1)/(k:ℝ) := by
  sorry

/-- The total number of coordinates in the odd uniform graph is positive. -/
theorem odd_uniform_graph_dimension_positive_coordinates {k : ℕ} :
    1≤(2*k-1)+1 := by
  sorry

/-- The old-coordinate count is positive in the odd uniform graph. -/
theorem odd_uniform_graph_dimension_positive_uniform_size {k : ℕ} (hk : 0<k) :
    0<2*k-1 := by
  sorry

theorem odd_uniform_graph_dimension {k : ℕ} (hk : 0<k) :
    D_b (separatedCutGraph (X:=ℕ) (odd_uniform_graph_dimension_positive_coordinates (k:=k))
      (anchorCutFamily (uniformFamily (2*k-1) k)
        (odd_uniform_graph_dimension_positive_uniform_size hk) (uniform_member_nonempty hk))) 1 =
      (k+1:ℕ) := by
  sorry

theorem odd_uniform_graph_ratio {k : ℕ} (hk : 0<k) :
    let G := separatedCutGraph (X:=ℕ) (odd_uniform_graph_dimension_positive_coordinates (k:=k))
      (anchorCutFamily (uniformFamily (2*k-1) k)
        (odd_uniform_graph_dimension_positive_uniform_size hk) (uniform_member_nonempty hk))
    Tendsto (fun b : ℕ ↦ ((D_b G b).toNat:ℝ)/(b:ℝ))
      atTop (𝓝 (3-1/(k:ℝ))) := by
  sorry

/-- Positive coordinate count in the balanced graph example. -/
theorem balanced_graph_dimension_positive_coordinates {k : ℕ} (hk : 0<k) :
    1≤2*k := by
  sorry

theorem balanced_graph_dimension {k : ℕ} (hk : 0<k) :
    D_b (separatedCutGraph (X:=ℕ) (balanced_graph_dimension_positive_coordinates hk) (balancedCuts k)) 1=(k+1:ℕ) := by
  sorry

theorem balanced_unbounded : ∀ M : ℕ, ∃ k, ∃ hk : 0<k,
    M < D_b (separatedCutGraph (X:=ℕ) (balanced_graph_dimension_positive_coordinates hk) (balancedCuts k)) 1 ∧
    tauStar (cutSides (balancedCuts k))=2 := by
  sorry

theorem full_power_exact_rate {r n : ℕ} (hr : 2≤r) :
    (tensorDimension (fullCoordinateCuts r) n:ℝ)=
      (tauStar (cutSides (fullCoordinateCuts r)))^n := by
  sorry

theorem balanced_power_rate {k : ℕ} (hk : 0<k) :
    Tendsto (fun n : ℕ ↦ (tensorDimension (balancedCuts k) n : ℝ)^((1:ℝ)/n))
      atTop (𝓝 2) := by
  sorry

end TensorExamples
end OrdinalGraphEmbeddings
