module

public import GraphSpectrum.Basic

@[expose] public section

/-!
# Quantities in the main results

Products retain the confusability convention. In the Fritz construction
the input is complemented explicitly, and the targets need not be finite.
-/
noncomputable section
open Filter
open scoped Classical

namespace GraphSpectrum

def blowupRatios (F G : Graph) (m : ℕ) : Set ℝ :=
  (fun f : Graph → ℝ => m * f F / f (G.blowup m)) '' spectrum

def maxRatio (F G : Graph) (m : ℕ) : ℝ := sSup (blowupRatios F G m)

def innerRatios (F G : Graph) : Set ℝ :=
  {q | ∃ f ∈ spectrum, ∃ H : Graph, Nonempty H.V ∧ q = f F * f H / f (G.lex H)}

def capacityRatios (U V : Graph) : Set ℝ :=
  {q | ∃ Z : Graph, Nonempty Z.V ∧ q = (U.strong Z).capacity / (V.strong Z).capacity}

def minimalRatios (U V : Graph) : Set ℝ :=
  (fun g : Graph → ℝ => g U / g V) '' minimals

def auxiliaryValue (U : Graph) : ℝ :=
  sSup {q | ∃ Z : Graph, Nonempty Z.V ∧ q = (U.strong Z).capacity / Z.capacity}

def admissibleCounts (X Y : Graph) (n : ℕ) : Set ℕ :=
  {c | 0 < c ∧ X.power n ≼ (Y.power n).copies c}

def sideCount (X Y : Graph) (n : ℕ) : ℕ := sInf (admissibleCounts X Y n)

def blockRate (X Y : Graph) (n : ℕ) : ℝ := Real.logb 2 (sideCount X Y n) / n

/-- Proposition 7.1 must also prove that this limit exists. -/
def rate (X Y : Graph) : ℝ := limUnder atTop (blockRate X Y)

def pointwiseSource (G : Graph) (l : ℕ) : Graph := (G.blowup l).copies (2 ^ l)

def pointwiseTarget (G : Graph) (l : ℕ) : Graph := G.blowup (l * 2 ^ l)

namespace Fritz

universe u

/-- Semiring-family laws in the homomorphism convention.
The join is expressed by two maps with all cross edges. -/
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

/-- Common neighbors, also for arbitrary infinite vertex sets. -/
def perp {V : Type u} (J : SimpleGraph V) (S : Set V) : Set V :=
  {x | ∀ y ∈ S, J.Adj x y}

def LinearLike (F : Family.{u}) : Prop :=
  ∀ (j : ℕ) (S : Set (F.V j)), S = perp (F.T j) (perp (F.T j) S) →
    ∃ r : ℕ, IsGreatest {n | ∃ c : Finset S, (SimpleGraph.induce S (F.T j)).IsClique c ∧
                                  c.card = n} r ∧
      Nonempty ((SimpleGraph.induce S (F.T j)).Hom (F.T r)) ∧
      Nonempty ((F.T r).Hom (SimpleGraph.induce S (F.T j)))

/-- A homomorphism from the complement of X lexicographically multiplied
by the complete graph on e vertices. -/
def Labels (F : Family.{u}) (X : Graph) (j e : ℕ) : Prop :=
  ∃ a : X.V → Fin e → F.V j,
    ∀ x y i k, X.graphᶜ.Adj x y ∨ (x = y ∧ i ≠ k) → (F.T j).Adj (a x i) (a y k)

def eta (F : Family.{u}) (X : Graph) : ℝ :=
  sInf {q | ∃ j e : ℕ, 0 < j ∧ 0 < e ∧ Labels F X j e ∧ q = (j : ℝ) / e}

/-- A point arising from a linear-like semiring family, extended by zero
at the empty graph. The relative topology is inherited from all observables. -/
def points : Set (Graph → ℝ) :=
  {f | f ∈ spectrum ∧ ∃ F : Family.{u}, LinearLike F ∧ ∀ X : Graph,
    f X = if _ : Nonempty X.V then eta F X else 0}

end Fritz
end GraphSpectrum
