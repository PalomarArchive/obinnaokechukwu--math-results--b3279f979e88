module
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.OrderIsoNat

/-! # Shared ordinal product and arc definitions

These are the objects in the selected hierarchy statements. -/

public section
open scoped Ordinal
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

end OrdinalGraphEmbeddings
