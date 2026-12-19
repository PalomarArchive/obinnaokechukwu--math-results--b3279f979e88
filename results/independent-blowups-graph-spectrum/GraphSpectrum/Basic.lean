module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Confusability and numerical invariants

The conventions of §§1–2 of *Independent blow-ups and the asymptotic spectrum of
graphs*. Labels are explicit; the order reflects confusability. Spectral points
are ordinary functions in the pointwise topology, not functions on a chosen list
of representatives. Graphs of order zero and powers of length zero are included.
-/
noncomputable section
open scoped Classical

namespace GraphSpectrum

/-- A finite simple graph, including its vertex type. -/
structure Graph where
  V : Type
  finite : Fintype V
  graph : SimpleGraph V

attribute [instance] Graph.finite

namespace Graph

def card (G : Graph) : ℕ := Fintype.card G.V

def conf (G : Graph) (x y : G.V) : Prop := x = y ∨ G.graph.Adj x y

/-- Contrapositive form of preservation of distinguishable pairs. -/
def Compare (G H : Graph) : Prop :=
  ∃ f : G.V → H.V, ∀ x y, H.conf (f x) (f y) → G.conf x y

end Graph

scoped infix:50 " ≼ " => Graph.Compare

namespace Graph

def Equivalent (G H : Graph) : Prop := G ≼ H ∧ H ≼ G

def edgeless (m : ℕ) : Graph := ⟨Fin m, inferInstance, ⊥⟩

def cycle (m : ℕ) : Graph := ⟨Fin m, inferInstance, SimpleGraph.cycleGraph m⟩

def add (G H : Graph) : Graph :=
  ⟨G.V ⊕ H.V, inferInstance, G.graph.sum H.graph⟩

/-- The product where both coordinate pairs must be confusable. -/
def strong (G H : Graph) : Graph :=
  ⟨G.V × H.V, inferInstance,
    SimpleGraph.fromRel (fun x y => G.conf x.1 y.1 ∧ H.conf x.2 y.2)⟩

/-- The first factor is outer. Different adjacent outer vertices hide all tags. -/
def lex (G H : Graph) : Graph :=
  ⟨G.V × H.V, inferInstance,
    SimpleGraph.fromRel (fun x y =>
      G.graph.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.conf x.2 y.2))⟩

/-- Strong power, with one empty word for n = 0. -/
def power (G : Graph) (n : ℕ) : Graph :=
  ⟨Fin n → G.V, inferInstance, SimpleGraph.fromRel (fun x y => ∀ i, G.conf (x i) (y i))⟩

def copies (G : Graph) (m : ℕ) : Graph := (edgeless m).strong G

def blowup (G : Graph) (m : ℕ) : Graph := G.lex (edgeless m)

def alpha (G : Graph) : ℕ := G.graph.indepNum

/-- Shannon capacity in alphabet units. Zero length is never used in the supremum. -/
def capacity (G : Graph) : ℝ :=
  sSup {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = ((G.power n).alpha : ℝ) ^ (1 / (n : ℝ))}

/-- Feasibility in the vertex form of the packing program in §2. -/
structure Feasible (G : Graph) (w : G.V → ℝ) : Prop where
  nonneg (x : G.V) : 0 ≤ w x
  clique (s : Finset G.V) : G.graph.IsClique (s : Set G.V) → ∑ x ∈ s, w x ≤ 1

def mass (G : Graph) (w : G.V → ℝ) : ℝ := ∑ x, w x

def kappa (G : Graph) : ℝ := sSup (G.mass '' {w | G.Feasible w})

def closed (G : Graph) (x : G.V) : Finset G.V := Finset.univ.filter (G.conf x)

def localMass (G : Graph) (w : G.V → ℝ) : ℝ :=
  sSup (Set.range fun x => ∑ y ∈ G.closed x, w y)

def degreeMax (G : Graph) : ℕ := sSup (Set.range fun x => (G.closed x).card - 1)

end Graph

/-- The loss in Lemma 4.1, with separate source mass D and target degree d. -/
def loss (D : ℝ) (d m : ℕ) (p : ℝ) : ℝ :=
  D ^ (1 - 1 / p) * (1 + (d : ℝ) * (m : ℝ) ^ (1 - p)) ^ (1 / p)

/-- The linear laws of Appendix A, without any multiplicativity hypothesis. -/
structure IsState (f : Graph → ℝ) : Prop where
  nonneg (X : Graph) : 0 ≤ f X
  unit : f (Graph.edgeless 1) = 1
  add (X Y : Graph) : f (X.add Y) = f X + f Y
  mono {X Y : Graph} : X ≼ Y → f X ≤ f Y

structure IsSpectral (f : Graph → ℝ) : Prop extends IsState f where
  mul (X Y : Graph) : f (X.strong Y) = f X * f Y

def spectrum : Set (Graph → ℝ) := {f | IsSpectral f}

def minimals : Set (Graph → ℝ) := {f | f ∈ spectrum ∧ ∀ g ∈ spectrum, g ≤ f → g = f}

def catalystRatios (U V : Graph) : Set ℝ :=
  {r | ∃ (a b : ℕ) (Z : Graph), 0 < a ∧ 0 < b ∧ Nonempty Z.V ∧
    (U.strong Z).copies b ≼ (V.strong Z).copies a ∧ r = (a : ℝ) / b}

def rho (U V : Graph) : ℝ := sSup ((fun f : Graph → ℝ => f U / f V) '' spectrum)

end GraphSpectrum
namespace GraphSpectrum.Graph
@[simp] theorem conf_refl (G : Graph) (x : G.V) : G.conf x x := .inl rfl

theorem conf_symm {G : Graph} {x y : G.V} (h : G.conf x y) : G.conf y x :=
  h.imp Eq.symm SimpleGraph.Adj.symm

private theorem conf_fromRel {V : Type} [Fintype V] (r : V → V → Prop)
    (hr : ∀ x, r x x) (hs : ∀ x y, r x y → r y x) (x y : V) :
    (Graph.mk V inferInstance (SimpleGraph.fromRel r)).conf x y ↔ r x y := by
  constructor
  · rintro (rfl | ⟨_, h | h⟩)
    · exact hr _
    · exact h
    · exact hs _ _ h
  · intro h
    by_cases hxy : x = y
    · exact .inl hxy
    · exact .inr ⟨hxy, .inl h⟩

@[simp] theorem conf_edgeless {m : ℕ} (x y : Fin m) :
    (edgeless m).conf x y ↔ x = y := by simp [conf, edgeless]

@[simp] theorem conf_strong {G H : Graph} (x y : G.V × H.V) :
    (G.strong H).conf x y ↔ G.conf x.1 y.1 ∧ H.conf x.2 y.2 :=
  conf_fromRel (fun x y : G.V × H.V => G.conf x.1 y.1 ∧ H.conf x.2 y.2)
    (fun _ => ⟨conf_refl _ _, conf_refl _ _⟩)
    (fun _ _ h => ⟨conf_symm h.1, conf_symm h.2⟩) x y

@[simp] theorem conf_lex {G H : Graph} (x y : G.V × H.V) :
    (G.lex H).conf x y ↔ G.graph.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.conf x.2 y.2) :=
  conf_fromRel (fun x y : G.V × H.V =>
    G.graph.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.conf x.2 y.2))
    (fun _ => .inr ⟨rfl, conf_refl _ _⟩)
    (fun _ _ h => h.imp SimpleGraph.Adj.symm (fun t => ⟨t.1.symm, conf_symm t.2⟩)) x y

@[simp] theorem conf_power {G : Graph} {n : ℕ} (x y : Fin n → G.V) :
    (G.power n).conf x y ↔ ∀ i, G.conf (x i) (y i) :=
  conf_fromRel (fun x y : Fin n → G.V => ∀ i, G.conf (x i) (y i))
    (fun _ _ => conf_refl _ _) (fun _ _ h i => conf_symm (h i)) x y

@[simp] theorem conf_copies {G : Graph} {m : ℕ} (x y : Fin m × G.V) :
    (G.copies m).conf x y ↔ x.1 = y.1 ∧ G.conf x.2 y.2 := by
  unfold copies
  exact (conf_strong (G := edgeless m) (H := G) x y).trans
    (and_congr_left' (conf_edgeless x.1 y.1))

@[simp] theorem conf_blowup {G : Graph} {m : ℕ} (x y : G.V × Fin m) :
    (G.blowup m).conf x y ↔ G.graph.Adj x.1 y.1 ∨ x = y := by
  unfold blowup
  exact (conf_lex (G := G) (H := edgeless m) x y).trans
    (or_congr Iff.rfl ((and_congr_right' (conf_edgeless x.2 y.2)).trans Prod.ext_iff.symm))

@[simp] theorem conf_add_ll {G H : Graph} (x y : G.V) :
    (G.add H).conf (Sum.inl x) (Sum.inl y) ↔ G.conf x y := by
  simp [conf, add]

@[simp] theorem conf_add_rr {G H : Graph} (x y : H.V) :
    (G.add H).conf (Sum.inr x) (Sum.inr y) ↔ H.conf x y := by
  simp [conf, add]

@[simp] theorem not_conf_add_lr {G H : Graph} (x : G.V) (y : H.V) :
    ¬ (G.add H).conf (Sum.inl x) (Sum.inr y) := by simp [conf, add]

@[simp] theorem not_conf_add_rl {G H : Graph} (x : H.V) (y : G.V) :
    ¬ (G.add H).conf (Sum.inr x) (Sum.inl y) := by simp [conf, add]

end GraphSpectrum.Graph
