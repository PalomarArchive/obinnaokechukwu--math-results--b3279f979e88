module

public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Push

public section

namespace WienerOrientations

open Finset
open scoped BigOperators

section Basic
noncomputable section
variable {V : Type*}

/-- An orientation chooses exactly one direction for every graph edge and adds no other arcs. -/
structure Orients (G : SimpleGraph V) (D : Digraph V) : Prop where
  support : ∀ x y, G.Adj x y ↔ D.Adj x y ∨ D.Adj y x
  asymmetric : ∀ {x y}, D.Adj x y → ¬D.Adj y x

/-- The digraph obtained by reversing every arc. -/
@[expose] def reverse (D : Digraph V) : Digraph V where
  Adj x y := D.Adj y x

/-- A directed walk of exactly the given length exists. A walk of length zero requires equal endpoints. -/
@[expose] def reachesIn (D : Digraph V) (x y : V) : ℕ → Prop
  | 0 => x = y
  | n+1 => ∃ z, D.Adj x z ∧ reachesIn D z y n

/-- The least length of a directed walk, with value zero if there is no such walk. -/
@[expose] def distance (D : Digraph V) (x y : V) : ℕ := sInf {n | reachesIn D x y n}

/-- There is no positive-length closed directed walk. -/
@[expose] def acyclic (D : Digraph V) : Prop := ∀ x n, ¬reachesIn D x x (n+1)

variable [Fintype V]

/-- The sum of directed distances over all ordered pairs of vertices; unreachable pairs contribute zero. -/
@[expose] def wiener (D : Digraph V) : ℕ := ∑ x, ∑ y, distance D x y

/-- The sum of distances at least two, excluding edge contributions and zero distances. -/
@[expose] def excess (D : Digraph V) : ℕ :=
  ∑ x, ∑ y, if 2 ≤ distance D x y then distance D x y else 0

/-- The least Wiener index among orientations of the given graph. -/
@[expose] def minimum (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ D : Digraph V, Orients G D ∧ wiener D = n}

/-- The graph has more than k vertices and remains connected after deleting any set of fewer than k vertices. -/
@[expose] def vertexConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧
    ∀ s : Finset V, s.card < k → (G.induce {v | v ∉ s}).Connected

/-- Any prescribed orientation of a nonempty-edge graph has a finite induced host of connectivity k, diameter two and one additional color. Exactly the displayed reversal pair minimizes; it preserves the prescribed arcs and distances and all other orientations pay at least the given positive gap. -/
theorem forcing (H : SimpleGraph V) (F : Digraph V) (h : Orients H F)
    (he : ∃ x y, H.Adj x y) (b k : ℕ) (hb : 0 < b) (hk : 0 < k) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W)
      (e : SimpleGraph.Embedding H G) (D : Digraph W),
      vertexConnected G k ∧ G.diam = 2 ∧ G.chromaticNumber = H.chromaticNumber + 1 ∧
      Orients G D ∧ Orients G (reverse D) ∧ D ≠ reverse D ∧
      (∀ x y, D.Adj (e x) (e y) ↔ F.Adj x y) ∧
      (∀ x y, distance D (e x) (e y) = distance F x y) ∧
      (∀ A : Digraph W, Orients G A →
        (wiener A = minimum G ↔ A = D ∨ A = reverse D)) ∧
      (∀ A : Digraph W, Orients G A → A ≠ D → A ≠ reverse D →
        minimum G + b ≤ wiener A) := by
  sorry

/-- For any positive gap and connectivity, a three-colorable graph of diameter two separates every acyclic orientation from the minimum by that gap. -/
theorem cycle_gap (b k : ℕ) (hb : 0 < b) (hk : 0 < k) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      G.Colorable 3 ∧ vertexConnected G k ∧ G.diam = 2 ∧
      ∀ D : Digraph W, Orients G D → acyclic D → minimum G + b ≤ wiener D := by
  sorry

end
end Basic

section Cut
noncomputable section
variable {V E W : Type*}

/-- A naming of the graph edges by an index type, choosing one endpoint order for each actual undirected edge without repetition. -/
structure EdgeNames (H : SimpleGraph V) (E : Type*) where
  left : E → V
  right : E → V
  adj : ∀ e, H.Adj (left e) (right e)
  cover : ∀ x y, H.Adj x y →
    ∃ e, (left e = x ∧ right e = y) ∨ (left e = y ∧ right e = x)
  unique : ∀ e f, ((left e = left f ∧ right e = right f) ∨
                     (left e = right f ∧ right e = left f)) → e = f

/-- The maximum number of edges whose endpoints receive different binary colors. -/
@[expose] def maxCut [Fintype V] [Fintype E] {H : SimpleGraph V} (e : EdgeNames H E) : ℕ :=
  by
  classical
  exact Finset.univ.sup fun c : V → Bool =>
    (Finset.univ.filter fun i => c (e.left i) ≠ c (e.right i)).card

/-- A subdivision replaces every named edge by its specified-length path, with fresh mutually distinct internal vertices and exactly the displayed path edges. -/
structure Subdivision {H : SimpleGraph V} (e : EdgeNames H E)
    (s : E → ℕ) (G : SimpleGraph W) where
  old : V ↪ W
  step : E → ℕ → W
  start : ∀ a, step a 0 = old (e.left a)
  finish : ∀ a, step a (s a) = old (e.right a)
  fresh : ∀ a i, 0 < i → i < s a → ∀ x, step a i ≠ old x
  distinct : ∀ a i b j, 0 < i → i < s a → 0 < j → j < s b →
      step a i = step b j → a = b ∧ i = j
  vertices : ∀ x, (∃ y, old y = x) ∨ ∃ a i, 0 < i ∧ i < s a ∧ step a i = x
  edges : ∀ x y, G.Adj x y ↔ ∃ a i, i < s a ∧
      ((step a i = x ∧ step a (i+1) = y) ∨ (step a i = y ∧ step a (i+1) = x))

variable [Fintype V] [Fintype E] [Fintype W]

/-- For distinct odd-length replacement paths of length at least three, the minimum is their total length plus twice the number of edges missed by a maximum cut. -/
theorem odd_subdivision {H : SimpleGraph V} (e : EdgeNames H E)
    (s : E → ℕ) (hs : ∀ a, 3 ≤ s a ∧ Odd (s a))
    (G : SimpleGraph W) (sub : Subdivision e s G) :
    minimum G = (∑ a, s a) + 2 * (Fintype.card E - maxCut e) := by
  sorry

/-- For a fixed admissible odd subdivision length, the resulting graph has the required girth and three colors, and the exact Wiener threshold is equivalent to the original maximum cut threshold. -/
theorem cut_decision {H : SimpleGraph V} (e : EdgeNames H E)
    (g s : ℕ) (_hg : 3 ≤ g) (hs : 3 ≤ s) (ht : Odd s) (hl : g ≤ 3*s)
    (G : SimpleGraph W) (sub : Subdivision e (fun _ => s) G) (K : ℤ) :
    G.Colorable 3 ∧ (g : ℕ∞) ≤ G.egirth ∧
      ((minimum G : ℤ) ≤ s * (Fintype.card E : ℤ) + 2 * ((Fintype.card E : ℤ) - K) ↔
        K ≤ (maxCut e : ℤ)) := by
  sorry

end
end Cut

namespace Verification
variable {V : Type*} [Fintype V]

/-- An array of claimed directed BFS levels. Its largest entry is the sentinel for unreachable pairs. -/
@[expose] abbrev Levels (V : Type*) [Fintype V] := V → V → Fin (Fintype.card V + 1)

/-- A certificate stores oriented arcs, a proposed proper three-coloring, and the claimed directed BFS levels. -/
structure Certificate (V : Type*) [Fintype V] where
  arcs : V → V → Bool
  color : V → Fin 3
  d : Levels V

/-- A Boolean outcome bundled with the number of local tests performed. -/
structure Check where
  passed : Bool
  count : ℕ

/-- Evaluate one decidable predicate and charge one local test. -/
@[expose] def test (p : Prop) [Decidable p] : Check := ⟨decide p,1⟩

/-- Require both checks to pass and charge both counts. -/
@[expose] def both (a b : Check) : Check := ⟨a.passed && b.passed, a.count+b.count⟩

/-- Require at least one check to pass and charge both counts. -/
@[expose] def either (a b : Check) : Check := ⟨a.passed || b.passed, a.count+b.count⟩

/-- Require every indexed check to pass and sum the work. -/
@[expose] def every {A : Type*} [Fintype A] (f : A → Check) : Check :=
  ⟨decide (∀ i, (f i).passed = true), ∑ i, (f i).count⟩

/-- Require some indexed check to pass and sum the work over all indices. -/
@[expose] def someOne {A : Type*} [Fintype A] (f : A → Check) : Check :=
  ⟨decide (∃ i, (f i).passed = true), ∑ i, (f i).count⟩

/-- Flip the result and retain its test count. -/
@[expose] def negate (a : Check) : Check := ⟨!a.passed, a.count⟩

/-- Check the claimed distances by zero diagonals, arc inequalities, and a one-step witness for each finite nonzero distance. -/
@[expose] def bfs [DecidableEq V] (c : Certificate V) : Check :=
  both (every fun x => test ((c.d x x).val = 0))
    (both (every fun x => every fun y => every fun z =>
        either (test (c.arcs x z = false)) (test ((c.d x y).val ≤ (c.d z y).val+1)))
      (every fun x => every fun y =>
        either (either (test (x = y)) (test (Fintype.card V ≤ (c.d x y).val)))
          (someOne fun z => both (test (c.arcs x z = true))
            (test ((c.d x y).val = (c.d z y).val+1)))))

/-- Sum all nonsentinel entries of the distance matrix. -/
@[expose] def value (d : Levels V) : ℕ :=
  ∑ x, ∑ y, if (d x y).val < Fintype.card V then (d x y).val else 0

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Check the input edges against the supplied arc choices and three-coloring. -/
@[expose] def validEdges (c : Certificate V) : Check :=
  every fun x => every fun y =>
    both (test (G.Adj x y ↔ c.arcs x y = true ∨ c.arcs y x = true))
      (both (test (c.arcs x y = true → ¬ c.arcs y x = true))
        (test (G.Adj x y → c.color x ≠ c.color y)))

/-- Reject any embedded cycle shorter than the given girth bound, using the stated finite local checks. -/
@[expose] def girth (g : ℕ) : Check :=
  every fun k : Fin g => every fun f : Fin k.val → V =>
    either (test (k.val ≤ 2)) (negate (every fun i => every fun j =>
      both (test (f i = f j → i = j))
        (test ((SimpleGraph.cycleGraph k.val).Adj i j → G.Adj (f i) (f j)))))

/-- Run the edge, girth, BFS and score-threshold checks on the supplied certificate. -/
@[expose] def verify (g t : ℕ) (c : Certificate V) : Check :=
  both (both (validEdges G c) (girth G g))
    (both (bfs c) ⟨decide (value c.d ≤ t), Fintype.card V ^ 2 + 1⟩)

/-- An accepting certificate exists exactly for three-colorable graphs of the required girth whose minimum Wiener index is at most the given threshold. -/
theorem result (g t : ℕ) :
    (∃ c, (verify G g t c).passed = true) ↔
      G.Colorable 3 ∧ (g : ℕ∞) ≤ G.egirth ∧ minimum G ≤ t := by
  sorry

/-- The actual number of local checks on a supplied certificate obeys the displayed bound, polynomial in vertex count only for fixed girth. -/
theorem test_bound (g t : ℕ) (c : Certificate V) :
    let n := Fintype.card V
    (verify G g t c).count ≤
      4*n^3 + 6*n^2 + n + 1 + g*(n+1)^g*(1+2*g^2) := by
  sorry

end Verification

namespace Routes
noncomputable section
open scoped Classical
variable {V E : Type*}

/-- The endpoint data, color assignment and base variant for the route construction. -/
structure Plan (V E : Type*) where
  tail : E → V
  head : E → V
  distinct : ∀ e, tail e ≠ head e
  color : V → ℕ
  shortBase : Bool

variable (P : Plan V E)

/-- Whether this edge needs the left color-correction bend. -/
@[expose] def leftBend (e : E) := P.shortBase = false ∧ P.color (P.tail e) = 0

/-- Whether this edge needs the right color-correction bend. -/
@[expose] def rightBend (e : E) := P.shortBase = false ∧ P.color (P.head e) = 1

/-- The number of vertices on the common chain. -/
@[expose] def chain : ℕ := if P.shortBase then 8 else 6

/-- The number of final color-correction sinks. -/
@[expose] def sinkCount : ℕ := if P.shortBase then 0 else 2

/-- The first position of the common chain. -/
@[expose] def first : Fin (chain P) := ⟨0,by unfold chain;split <;> decide⟩

/-- The final position of the common chain. -/
@[expose] def last : Fin (chain P) := ⟨chain P - 1,by unfold chain;split <;> decide⟩

/-- The two disjoint families of end vertices indexed by named edges and their repeats. -/
@[expose] abbrev End (E : Type*) (M : ℕ) := (E × Fin M) ⊕ (E × Fin M)

/-- The original vertices, common chain, optional bends and final sinks. -/
@[expose] abbrev Core := V ⊕ Fin (chain P) ⊕ {e // leftBend P e} ⊕ {e // rightBend P e} ⊕ Fin (sinkCount P)

/-- The combined vertex type for the route construction. -/
@[expose] abbrev Vertex (M : ℕ) := End E M ⊕ Core P

variable {P} {M : ℕ}

/-- A left end vertex for the named edge and repeat index. -/
@[expose, match_pattern] abbrev left (e : E) (i : Fin M) : Vertex P M := .inl (.inl (e,i))

/-- A right end vertex for the named edge and repeat index. -/
@[expose, match_pattern] abbrev right (e : E) (i : Fin M) : Vertex P M := .inl (.inr (e,i))

/-- The embedded original vertex. -/
@[expose, match_pattern] abbrev old (x : V) : Vertex P M := .inr (.inl x)

/-- A vertex of the common chain. -/
@[expose, match_pattern] abbrev z (i : Fin (chain P)) : Vertex P M := .inr (.inr (.inl i))

/-- The left color-correction bend for this named edge. -/
@[expose, match_pattern] abbrev bendL (e : {e // leftBend P e}) : Vertex P M := .inr (.inr (.inr (.inl e)))

/-- The right color-correction bend for this named edge. -/
@[expose, match_pattern] abbrev bendR (e : {e // rightBend P e}) : Vertex P M := .inr (.inr (.inr (.inr (.inl e))))

/-- A final correction sink. -/
@[expose, match_pattern] abbrev sink (i : Fin (sinkCount P)) : Vertex P M := .inr (.inr (.inr (.inr (.inr i))))

/-- The color index of the named vertex in the route construction. -/
@[expose] def hue : Vertex P M → ℕ
  | left _ _ => 0
  | right _ _ => 1
  | old x => P.color x
  | z i => (i.val+1)%2
  | bendL _ => 1
  | bendR _ => 0
  | sink i => i.val

/-- The allowed arcs of the route construction, retaining the original arcs and the explicitly specified additional routes. -/
inductive Arc (P : Plan V E) (M : ℕ) (D : Digraph V) : Vertex P M → Vertex P M → Prop where
  | internal {x y} : D.Adj x y → Arc P M D (old x) (old y)
  | cross {e f} (i j) : e ≠ f → Arc P M D (left e i) (right f j)
  | enter {e} (i) : ¬leftBend P e → Arc P M D (left e i) (old (P.tail e))
  | enterB (e : {e // leftBend P e}) (i) : Arc P M D (left e.val i) (bendL e)
  | enterH (e : {e // leftBend P e}) : Arc P M D (bendL e) (old (P.tail e.val))
  | leave {e} (i) : ¬rightBend P e → Arc P M D (old (P.head e)) (right e i)
  | leaveH (e : {e // rightBend P e}) : Arc P M D (old (P.head e.val)) (bendR e)
  | leaveB (e : {e // rightBend P e}) (i) : Arc P M D (bendR e) (right e.val i)
  | start (e i) : Arc P M D (left e i) (z (first P))
  | next {i j : Fin (chain P)} : i.val+1 = j.val → Arc P M D (z i) (z j)
  | finish (e i) : Arc P M D (z (last P)) (right e i)
  | final {x} (i : Fin (sinkCount P)) : (∀ j, x ≠ sink j) → hue x ≠ i.val → Arc P M D x (sink i)

/-- The digraph with the prescribed routes and original orientation. -/
@[expose] def expand (P : Plan V E) (M : ℕ) (D : Digraph V) : Digraph (Vertex P M) where
  Adj := Arc P M D

variable (P : Plan V E) (M : ℕ)

/-- The underlying undirected graph of the route expansion. -/
@[expose] def B (F : Digraph V) := (expand P M F).toSimpleGraphInclusive

variable [Fintype E]

/-- The number of left correction bends. -/
@[expose] def nL := Fintype.card {e // leftBend P e}

/-- The number of right correction bends. -/
@[expose] def nR := Fintype.card {e // rightBend P e}

/-- The number of rank layers for this base variant. -/
@[expose] def pCount := if P.shortBase then 10 else 10 + nL P + nR P

/-- The rank position of the given route vertex. -/
@[expose] def position : Vertex P M → ℕ :=
  Sum.elim (Sum.elim (fun _ => 0) (fun _ => if P.shortBase then 9 else 8 + nL P + nR P))
    (Sum.elim (fun _ => if P.shortBase then 4 else 7 + nL P)
      (Sum.elim (fun i => i.val+1)
        (Sum.elim (fun e => 7 + (Fintype.equivFin {e // leftBend P e} e).val)
          (Sum.elim (fun e => 8 + nL P + (Fintype.equivFin {e // rightBend P e} e).val)
            (fun _ => 9 + nL P + nR P)))))

set_option backward.proofsInPublic true in
omit [Fintype E] in
theorem normal_of_sink (i : Fin (sinkCount P)) : P.shortBase = false := by
  have := i.isLt
  unfold sinkCount at this
  split at this <;> simp_all

set_option backward.proofsInPublic true in
theorem before_sink (hs : P.shortBase = false)
    {x : Vertex P M} (hx : ∀ j, x ≠ sink j) :
    position P M x < 9 + nL P + nR P := by
  rcases x with (⟨e,i⟩|⟨e,i⟩)|x|i|l|r|j
  · exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 8) (Nat.le_add_right .. |>.trans (Nat.le_add_right ..))
  · simp [position,hs]
  · simp only [position,hs,Bool.false_eq_true,ite_false]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (of_decide_eq_true rfl : 7 < 9) _) (Nat.le_add_right ..)
  · have hi := i.isLt
    simp [chain,hs] at hi
    exact (Nat.add_lt_add_right hi 1).trans_le ((of_decide_eq_true rfl : 7 ≤ 9).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  · exact (Nat.add_lt_add_left (Fintype.equivFin {e // leftBend P e} l).isLt 7).trans_le
      ((Nat.add_le_add_right (of_decide_eq_true rfl : 7 ≤ 9) _).trans (Nat.le_add_right ..))
  · exact (Nat.add_lt_add_left (Fintype.equivFin {e // rightBend P e} r).isLt (8+nL P))
      |>.trans_le (Nat.add_le_add_right (Nat.add_le_add_right (of_decide_eq_true rfl : 8 ≤ 9) _) _)
  · exact (hx j rfl).elim

set_option backward.proofsInPublic true in
theorem position_lt (x : Vertex P M) : position P M x < pCount P := by
  by_cases hs : P.shortBase = false
  · simp only [pCount,hs,Bool.false_eq_true,ite_false]
    by_cases hx : ∀ j, x ≠ sink j
    · exact (before_sink P M hs hx).trans (Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.lt_succ_self 9) _) _)
    push Not at hx
    obtain ⟨j,rfl⟩ := hx
    simp [position]
  · rcases x with (⟨e,i⟩|⟨e,i⟩)|x|i|l|r|j
    · simp [position,pCount,show P.shortBase = true by simpa using hs]
    · simp [position,pCount,show P.shortBase = true by simpa using hs]
    · simp [position,pCount,show P.shortBase = true by simpa using hs]
    · have ht : P.shortBase = true := by simpa using hs
      have hi := i.isLt
      simp [chain,ht] at hi
      simp only [position,pCount,ht]
      exact (Nat.add_lt_add_right hi 1).trans (Nat.lt_succ_self 9)
    · exact (hs l.property.1).elim
    · exact (hs r.property.1).elim
    · exact (hs (normal_of_sink P j)).elim

/-- The position viewed as an index into the finite set of layers. -/
@[expose] def rank (x : Vertex P M) : Fin (pCount P) := ⟨position P M x,position_lt P M x⟩

end
end Routes

namespace Layers
noncomputable section
variable {V : Type*} {p N : ℕ} {dropFirst : Bool}

/-- The source blocks retained, optionally excluding block zero. -/
@[expose] abbrev Block (p : ℕ) (dropFirst : Bool) := {i : Fin p // dropFirst = false ∨ 0 < i.val}

/-- The source vertices indexed by their block and a repeat index. -/
@[expose] abbrev Source (p N : ℕ) (dropFirst : Bool) := Block p dropFirst × Fin N

/-- Original base vertices together with the new source and sink vertices. -/
@[expose] abbrev Vertex (V : Type*) (p N : ℕ) (dropFirst : Bool) := V ⊕ (Source p N dropFirst ⊕ Fin N)

/-- The adjacency relation of the layered host. -/
@[expose] def related (B : SimpleGraph V) (rank : V → Fin p) :
    Vertex V p N dropFirst → Vertex V p N dropFirst → Prop
  | .inl x, .inl y => B.Adj x y
  | .inr (.inl s), .inl x => s.1.val ≤ rank x
  | .inl x, .inr (.inl s) => s.1.val ≤ rank x
  | .inr (.inl _), .inr (.inr _) => True
  | .inr (.inr _), .inr (.inl _) => True
  | _, _ => False

/-- The simple graph of the layered host. -/
@[expose] def host (B : SimpleGraph V) (rank : V → Fin p) (N : ℕ) (dropFirst : Bool) :
    SimpleGraph (Vertex V p N dropFirst) where
  Adj := related B rank
  symm := by
    constructor
    rintro (x | s | t) (y | r | u) h <;> simp only [related] at h ⊢ <;>
      first | exact h | exact h.symm
  loopless := by
    constructor
    rintro (x | s | t) h
    · exact (B.loopless.irrefl _) h
    · exact h
    · exact h

/-- The specified orientation of the layered host extending the given base orientation. -/
@[expose] def extend (rank : V → Fin p) (N : ℕ) (dropFirst : Bool) (D : Digraph V) :
    Digraph (Vertex V p N dropFirst) where
  Adj
    | .inl x, .inl y => D.Adj x y
    | .inr (.inl s), .inl x => s.1.val ≤ rank x
    | .inr (.inl _), .inr (.inr _) => True
    | _, _ => False

end
end Layers

namespace Small
noncomputable section
open Routes Finset
open scoped Classical

theorem miniFourNeZero : NeZero (4 : ℕ) := ⟨Nat.succ_ne_zero 3⟩

@[expose] def clock : Digraph (Fin 4) where
  Adj x y := Fin.add x (@Fin.ofNat 4 miniFourNeZero 1) = y

theorem miniDistinct : ∀ e : Fin 4, e ≠ Fin.add e (@Fin.ofNat 4 miniFourNeZero 1) := of_decide_eq_true rfl

@[expose] def mini : Plan (Fin 4) (Fin 4) where
  tail x := x
  head x := Fin.add x (@Fin.ofNat 4 miniFourNeZero 1)
  distinct := miniDistinct
  color _ := 0
  shortBase := true

@[expose] abbrev Example := Layers.Vertex (Vertex mini 8) (pCount mini) 1842 true

/-- The literal graph of the explicit shorter counterexample. -/
@[expose] def graph : SimpleGraph Example := Layers.host (B mini 8 clock) (rank mini 8) 1842 true

/-- The prescribed minimizing orientation of that literal graph. -/
@[expose] def winner : Digraph Example := Layers.extend (rank mini 8) 1842 true (expand mini 8 clock)

/-- The literal smaller counterexample has exactly 18,496 vertices. -/
theorem example_size : Fintype.card Example = 18496 := by
  sorry

/-- The literal graph has exactly one minimizing reversal pair and both orientations are cyclic. Its displayed winner has excess 3,681. -/
theorem explicit_example :
    Orients graph winner ∧ winner ≠ reverse winner ∧
    excess winner = 3681 ∧ wiener winner = minimum graph ∧
    (∀ A, Orients graph A → (wiener A = minimum graph ↔ A = winner ∨ A = reverse winner)) ∧
    (∀ A, Orients graph A → wiener A = minimum graph → ¬ acyclic A) := by
  sorry

end
end Small

end WienerOrientations
