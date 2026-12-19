module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

public section

noncomputable section
open Filter
open scoped Classical BigOperators Topology

namespace GraphSpectrum

/-- A finite simple graph with its vertex type and a finite enumeration, allowing the empty graph. -/
structure Graph where
  V : Type
  finite : Fintype V
  graph : SimpleGraph V

attribute [instance] Graph.finite

namespace Graph

/-- Two vertices are confusable when they are equal or adjacent. -/
@[expose] def conf (G : Graph) (x y : G.V) : Prop := x = y ∨ G.graph.Adj x y

/-- A comparison holds when some vertex map preserves distinguishable pairs: if the images are confusable, the original pair was confusable. -/
@[expose] def Compare (G H : Graph) : Prop :=
  ∃ f : G.V → H.V, ∀ x y, H.conf (f x) (f y) → G.conf x y

end Graph

scoped infix:50 " ≼ " => Graph.Compare

namespace Graph

/-- The graph on m vertices with no edges. -/
@[expose] def edgeless (m : ℕ) : Graph := ⟨Fin m, inferInstance, ⊥⟩

/-- The disjoint union of the two graphs, with no adjacency between summands. -/
@[expose] def add (G H : Graph) : Graph :=
  ⟨G.V ⊕ H.V, inferInstance, G.graph.sum H.graph⟩

/-- The strong product: distinct pairs are adjacent when both coordinate pairs are confusable. -/
@[expose] def strong (G H : Graph) : Graph :=
  ⟨G.V × H.V, inferInstance,
    SimpleGraph.fromRel (fun x y => G.conf x.1 y.1 ∧ H.conf x.2 y.2)⟩

/-- The lexicographic product with the first graph outer: adjacent outer vertices hide the inner coordinate, and equal outer vertices are compared within the inner graph. -/
@[expose] def lex (G H : Graph) : Graph :=
  ⟨G.V × H.V, inferInstance,
    SimpleGraph.fromRel (fun x y =>
      G.graph.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.conf x.2 y.2))⟩

/-- The strong power on words of length n, including one empty word at length zero. -/
@[expose] def power (G : Graph) (n : ℕ) : Graph :=
  ⟨Fin n → G.V, inferInstance, SimpleGraph.fromRel (fun x y => ∀ i, G.conf (x i) (y i))⟩

/-- The disjoint union of m indexed copies of the graph. -/
@[expose] def copies (G : Graph) (m : ℕ) : Graph := (edgeless m).strong G

/-- Replace every vertex by m independent copies, joining all vertices across fibres whenever their outer vertices are adjacent. -/
@[expose] def blowup (G : Graph) (m : ℕ) : Graph := G.lex (edgeless m)

/-- The maximum cardinality of an independent set. -/
@[expose] def alpha (G : Graph) : ℕ := G.graph.indepNum

/-- Shannon capacity in alphabet units: the supremum of the n-th roots of the independence numbers of positive strong powers. -/
@[expose] def capacity (G : Graph) : ℝ :=
  sSup {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = ((G.power n).alpha : ℝ) ^ (1 / (n : ℝ))}

/-- A fractional packing assigns nonnegative weights to vertices, with total weight at most one on each clique. -/
structure Feasible (G : Graph) (w : G.V → ℝ) : Prop where
  nonneg (x : G.V) : 0 ≤ w x
  clique (s : Finset G.V) : G.graph.IsClique (s : Set G.V) → ∑ x ∈ s, w x ≤ 1

/-- The sum of the weights over all vertices. -/
@[expose] def mass (G : Graph) (w : G.V → ℝ) : ℝ := ∑ x, w x

/-- The fractional packing number: the supremum of the total weights of feasible fractional packings. -/
@[expose] def kappa (G : Graph) : ℝ := sSup (G.mass '' {w | G.Feasible w})

end Graph

/-- A nonnegative graph function that takes value one on the one-vertex graph, is additive under disjoint union and is monotone for comparison. -/
structure IsState (f : Graph → ℝ) : Prop where
  nonneg (X : Graph) : 0 ≤ f X
  unit : f (Graph.edgeless 1) = 1
  add (X Y : Graph) : f (X.add Y) = f X + f Y
  mono {X Y : Graph} : X ≼ Y → f X ≤ f Y

/-- A state that also multiplies under the strong product. -/
structure IsSpectral (f : Graph → ℝ) : Prop extends IsState f where
  mul (X Y : Graph) : f (X.strong Y) = f X * f Y

/-- The set of all spectral points. -/
@[expose] def spectrum : Set (Graph → ℝ) := {f | IsSpectral f}

/-- The spectral points with no distinct pointwise smaller spectral point. -/
@[expose] def minimals : Set (Graph → ℝ) := {f | f ∈ spectrum ∧ ∀ g ∈ spectrum, g ≤ f → g = f}

/-- The ratios m times f(F) divided by f(B_m(G)), with one spectral point used in each ratio. -/
@[expose] def blowupRatios (F G : Graph) (m : ℕ) : Set ℝ :=
  (fun f : Graph → ℝ => m * f F / f (G.blowup m)) '' spectrum

/-- The supremum of the blow-up ratios at fixed m. The ratio theorem proves attainment for positive m and nonempty outer graphs. -/
@[expose] def maxRatio (F G : Graph) (m : ℕ) : ℝ := sSup (blowupRatios F G m)

/-- The ratios f(F) times f(H) divided by f(G lex H), over spectral points and nonempty inner graphs H. -/
@[expose] def innerRatios (F G : Graph) : Set ℝ :=
  {q | ∃ f ∈ spectrum, ∃ H : Graph, Nonempty H.V ∧ q = f F * f H / f (G.lex H)}

/-- The positive numbers of noiseless labels for which the source strong power compares to that many copies of the target strong power. -/
@[expose] def admissibleCounts (X Y : Graph) (n : ℕ) : Set ℕ :=
  {c | 0 < c ∧ X.power n ≼ (Y.power n).copies c}

/-- The least admissible positive label count when the admissible set is nonempty. -/
@[expose] def sideCount (X Y : Graph) (n : ℕ) : ℕ := sInf (admissibleCounts X Y n)

/-- The number of noiseless bits per input symbol at block length n, using the base-two logarithm of the label count. -/
@[expose] def blockRate (X Y : Graph) (n : ℕ) : ℝ := Real.logb 2 (sideCount X Y n) / n

/-- The limit-under value of the normalized block rate as block length tends to infinity; the library proves existence for nonempty source and target graphs. -/
@[expose] def rate (X Y : Graph) : ℝ := limUnder atTop (blockRate X Y)

/-- For two nonempty finite graphs, the limit of the optimized independent-blow-up ratios and the supremum over arbitrary nonempty inner graphs both equal the fractional packing of the numerator graph divided by the capacity of the denominator graph. Each positive blow-up size has an attained maximum. -/
theorem ratio (F G : Graph) (hF : Nonempty F.V) (hG : Nonempty G.V) :
    Tendsto (maxRatio F G) atTop (𝓝 (F.kappa / G.capacity)) ∧
    IsLUB (innerRatios F G) (F.kappa / G.capacity) ∧
    ∀ m, 0 < m → IsGreatest (blowupRatios F G m) (maxRatio F G m) := by
  sorry

/-- A nonempty outer graph is lexicographically multiplicative for every spectral point and every inner graph exactly when its capacity equals its fractional packing number. -/
theorem criterion (G : Graph) (hG : Nonempty G.V) :
    (∀ f ∈ spectrum, ∀ H : Graph, f (G.lex H) = f G * f H) ↔ G.capacity = G.kappa := by
  sorry

/-- For every spectral point, some spectral point on all strong products is bounded by the original point on the corresponding lexicographic products. Every pointwise minimal spectral point multiplies on all lexicographic products. -/
theorem minimal_products :
    (∀ f ∈ spectrum, ∃ g ∈ spectrum, ∀ X Y : Graph, g (X.strong Y) ≤ f (X.lex Y)) ∧
    ∀ g ∈ minimals, ∀ X Y : Graph, g (X.lex Y) = g X * g Y := by
  sorry

/-- For a nonempty graph, simulating m disjoint copies by its independent m-fold blow-up tends to the base-two logarithm of fractional packing divided by capacity in extra bits per symbol. For every positive size and block length the reverse needs just one side label, hence no extra bits. -/
theorem blowup_rate {G : Graph} (hG : Nonempty G.V) :
    Tendsto (fun m => rate (G.copies m) (G.blowup m)) atTop
      (𝓝 (Real.logb 2 (G.kappa / G.capacity))) ∧
    ∀ m n, 0 < m → 0 < n → sideCount (G.blowup m) (G.copies m) n = 1 := by
  sorry

namespace Graph

/-- The cycle graph on m cyclically indexed vertices. -/
@[expose] def cycle (m : ℕ) : Graph := ⟨Fin m, inferInstance, SimpleGraph.cycleGraph m⟩

/-- The closed neighborhood of a vertex, including the vertex itself. -/
@[expose] def closed (G : Graph) (x : G.V) : Finset G.V := Finset.univ.filter (G.conf x)

/-- The maximum total assigned weight in a single closed neighborhood. -/
@[expose] def localMass (G : Graph) (w : G.V → ℝ) : ℝ :=
  sSup (Set.range fun x => ∑ y ∈ G.closed x, w y)

/-- The maximum degree, computed from the closed neighborhood sizes minus one. -/
@[expose] def degreeMax (G : Graph) : ℕ := sSup (Set.range fun x => (G.closed x).card - 1)

end Graph

/-- The sampling loss factor, using the source maximum neighborhood mass, target maximum degree, tag count and real exponent. -/
@[expose] def loss (D : ℝ) (d m : ℕ) (p : ℝ) : ℝ :=
  D ^ (1 - 1 / p) * (1 + (d : ℝ) * (m : ℝ) ^ (1 - p)) ^ (1 / p)

universe u

namespace Fritz

/-- An indexed graph family with empty zero and nonempty unit, compatible with joins for index addition and with disjunctive products for index multiplication. -/
structure Family where
  V : ℕ → Type u
  T : ∀ j, SimpleGraph (V j)
  zero : IsEmpty (V 0)
  one : Nonempty (V 1)
  join (i j : ℕ) : ∃ (l : V i → V (i + j)) (r : V j → V (i + j)),
    (∀ a b, (T i).Adj a b → (T (i + j)).Adj (l a) (l b)) ∧
    (∀ a b, (T j).Adj a b → (T (i + j)).Adj (r a) (r b)) ∧
    ∀ a b, (T (i + j)).Adj (l a) (r b)
  disjunctive (i j : ℕ) : ∃ f : V i × V j → V (i * j),
    ∀ a b, (T i).Adj a.1 b.1 ∨ (T j).Adj a.2 b.2 → (T (i * j)).Adj (f a) (f b)

/-- The set of vertices adjacent to every vertex of the given set. -/
@[expose] def perp {V : Type u} (J : SimpleGraph V) (S : Set V) : Set V :=
  {x | ∀ y ∈ S, J.Adj x y}

/-- Each double-perpendicular set has a greatest finite clique size, and its induced graph admits homomorphisms to and from the family graph at that size. -/
@[expose] def LinearLike (F : Family.{u}) : Prop :=
  ∀ (j : ℕ) (S : Set (F.V j)), S = perp (F.T j) (perp (F.T j) S) →
    ∃ r : ℕ, IsGreatest {n | ∃ c : Finset S, (SimpleGraph.induce S (F.T j)).IsClique c ∧
                                  c.card = n} r ∧
      Nonempty ((SimpleGraph.induce S (F.T j)).Hom (F.T r)) ∧
      Nonempty ((F.T r).Hom (SimpleGraph.induce S (F.T j)))

/-- A homomorphism labeling the complement of X with e mutually adjacent tags at each vertex, into the family graph at index j. -/
@[expose] def Labels (F : Family.{u}) (X : Graph) (j e : ℕ) : Prop :=
  ∃ a : X.V → Fin e → F.V j,
    ∀ x y i k, X.graphᶜ.Adj x y ∨ (x = y ∧ i ≠ k) → (F.T j).Adj (a x i) (a y k)

/-- The infimum of index-to-tag ratios of valid labels with positive index and tag count. -/
@[expose] def eta (F : Family.{u}) (X : Graph) : ℝ :=
  sInf {q | ∃ j e : ℕ, 0 < j ∧ 0 < e ∧ Labels F X j e ∧ q = (j : ℝ) / e}

/-- Spectral points coming from these fractional labels for a linear-like family, with value zero on the empty graph. -/
@[expose] def points : Set (Graph → ℝ) :=
  {f | f ∈ spectrum ∧ ∃ F : Family.{u}, LinearLike F ∧ ∀ X : Graph,
    f X = if _ : Nonempty X.V then eta F X else 0}

end Fritz

/-- For the pentagon as both outer graphs, the supremum of the lexicographic ratios is the square root of five divided by two. -/
theorem pentagon_ratio :
    IsLUB (innerRatios (Graph.cycle 5) (Graph.cycle 5)) (Real.sqrt 5 / 2) := by
  sorry

/-- For each of the two literal tag counts, two to the twenty-fourth and two to the twenty-second, a spectral point strictly undercounts the pentagon blow-up compared with the product prediction. The point is not specified explicitly. -/
theorem pentagon_witnesses : ∀ m : ℕ, m = 2^24 ∨ m = 2^22 →
    ∃ f ∈ spectrum, f ((Graph.cycle 5).blowup m) < m * f (Graph.cycle 5) := by
  sorry

/-- The fractional points from linear-like semiring families are not dense in the spectrum for pointwise convergence, and do not exhaust it. -/
theorem fritz_not_dense :
    ¬ spectrum ⊆ closure Fritz.points.{u} ∧ Fritz.points.{u} ≠ spectrum := by
  sorry

/-- A comparison into tagged target words bounds the expected retained source packing mass by the target independence number times the explicit sampling loss, using separate source neighborhood mass and target degree. -/
theorem sampling (F G : Graph) (hF : Nonempty F.V) (_hG : Nonempty G.V) (w : F.V → ℝ)
    (hw : F.Feasible w) (hw' : 0 < F.mass w) {s t n m : ℕ}
    (hs : 0 < s) (_ht : 0 < t) (_hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp : 1 < p)
    (h : (F.power n).copies s ≼ ((G.blowup m).power n).copies t) :
    (s : ℝ) * (F.mass w / m)^n ≤ (t : ℝ) * (G.power n).alpha *
      loss (F.localMass w) G.degreeMax m p ^ n := by
  sorry

/-- Positive strong powers of the independent blow-up and the disjoint copies have exactly the same independence number after multiplication by any auxiliary graph, with the displayed common scaling factor. -/
theorem independence_counts (G Y : Graph) {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n) :
    (((G.blowup m).power n).strong Y).alpha = m ^ n * ((G.power n).strong Y).alpha ∧
    (((G.copies m).power n).strong Y).alpha = m ^ n * ((G.power n).strong Y).alpha := by
  sorry

end GraphSpectrum
