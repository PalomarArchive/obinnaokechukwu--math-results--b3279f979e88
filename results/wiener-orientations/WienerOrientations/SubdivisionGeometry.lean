module

public import WienerOrientations.Minimum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Girth

@[expose] public section

/-! Odd subdivisions: Section 6, Theorem 6.1 and the threshold in Corollary 6.2. -/
namespace WienerOrientations
open Finset
noncomputable section

variable {V E W : Type*}

/-- A choice of endpoint order for every edge, bijective after forgetting order. -/
structure EdgeNames (H : SimpleGraph V) (E : Type*) where
  left : E → V
  right : E → V
  adj : ∀ e, H.Adj (left e) (right e)
  cover : ∀ x y, H.Adj x y →
    ∃ e, (left e = x ∧ right e = y) ∨ (left e = y ∧ right e = x)
  unique : ∀ e f, ((left e = left f ∧ right e = right f) ∨
                     (left e = right f ∧ right e = left f)) → e = f

def maxCut [Fintype V] [Fintype E] {H : SimpleGraph V} (e : EdgeNames H E) : ℕ :=
  by
  classical
  exact Finset.univ.sup fun c : V → Bool =>
    (Finset.univ.filter fun i => c (e.left i) ≠ c (e.right i)).card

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

/-- Every simple graph admits one representative order on each edge. -/
theorem EdgeNames.exists_names (H : SimpleGraph V) :
    Nonempty (EdgeNames H H.edgeSet) := by
  classical
  have rep (a : H.edgeSet) : ∃ x y : V, s(x, y) = a.val := by
    exact Sym2.inductionOn (f := fun z => ∃ x y : V, s(x, y) = z)
      a.val (fun x y => ⟨x, y, rfl⟩)
  choose l r h using rep
  refine ⟨l, r, ?_, ?_, ?_⟩
  · intro a
    exact H.mem_edgeSet.mp ((h a).symm ▸ a.property)
  · intro x y hxy
    exact ⟨⟨s(x, y), H.mem_edgeSet.mpr hxy⟩, Sym2.eq_iff.mp (h _)⟩
  · intro a b hab
    apply Subtype.ext
    exact (h a).symm.trans ((Sym2.eq_iff.mpr hab).trans (h b))

/-- The edge names enumerate the actual unordered edges without multiplicity. -/
theorem EdgeNames.card [Fintype V] [Fintype E] {H : SimpleGraph V} (e : EdgeNames H E) :
    Fintype.card E = edgeCount H := by
  classical
  change univ.card = H.edgeFinset.card
  refine Finset.card_bij (fun a _ => s(e.left a, e.right a)) ?_ ?_ ?_
  · exact fun a _ => SimpleGraph.mem_edgeFinset.mpr (H.mem_edgeSet.mpr (e.adj a))
  · exact fun a _ b _ h => e.unique a b (Sym2.eq_iff.mp h)
  · intro b
    induction b using Sym2.inductionOn with
    | _ x y =>
      intro hb
      obtain ⟨a, ha⟩ := e.cover x y (H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hb))
      exact ⟨a, mem_univ a, Sym2.eq_iff.mpr ha⟩

namespace Subdivision

abbrev Vertices (V : Type*) {E : Type*} (s : E → ℕ) :=
  V ⊕ (Σ a, Fin (s a - 1))

variable {H : SimpleGraph V} {e : EdgeNames H E} {s : E → ℕ} {G : SimpleGraph W}

/-- Coordinates: position 0 and position s are old; i+1 is internal if i < s-1. -/
def point (e : EdgeNames H E) (s : E → ℕ) (a : E) (i : ℕ) : Vertices V s :=
  if _h0 : i = 0 then .inl (e.left a) else
  if h : i < s a then .inr ⟨a, ⟨i-1, by omega⟩⟩ else .inl (e.right a)

theorem point_inner {a : E} {i : ℕ} (hi : 0 < i) (hi' : i < s a) :
    point e s a i = .inr ⟨a, ⟨i-1, by omega⟩⟩ := by
  simp [point, hi.ne', hi']

private theorem point_ne (hs : ∀ a, 3 ≤ s a) (a : E) (i : ℕ) (hi : i < s a) :
    point e s a i ≠ point e s a (i+1) := by
  have h := hs a
  by_cases h0 : i = 0
  · subst i
    simp [point, show 1 < s a by omega]
  rw [point_inner (by omega) hi]
  by_cases hn : i + 1 < s a
  · rw [point_inner (by omega) hn]
    intro he
    have := congrArg (fun p : Σ a, Fin (s a - 1) => p.2.val) (Sum.inr.inj he)
    change i-1 = i+1-1 at this
    omega
  · simp [point, hn]

/-- No surplus vertices or edges, even on the empty graph. -/
theorem exists_graph {H : SimpleGraph V} (e : EdgeNames H E)
    (s : E → ℕ) (hs : ∀ a, 3 ≤ s a) :
    ∃ G : SimpleGraph (Vertices V s), Nonempty (Subdivision e s G) := by
  let G : SimpleGraph (Vertices V s) :=
    { Adj := fun x y => ∃ a i, i < s a ∧
        ((point e s a i = x ∧ point e s a (i+1) = y) ∨
         (point e s a i = y ∧ point e s a (i+1) = x))
      symm := ⟨fun x y ⟨a, i, hi, h⟩ => ⟨a, i, hi, h.symm⟩⟩
      loopless := by
        constructor
        rintro x ⟨a, i, hi, h | h⟩ <;>
          exact point_ne hs a i hi (h.1.trans h.2.symm) }
  refine ⟨G, ⟨⟨⟨Sum.inl, Sum.inl_injective⟩, point e s, ?_, ?_, ?_, ?_, ?_, fun _ _ => Iff.rfl⟩⟩⟩
  · intro a
    simp [point]
  · intro a
    simp [point, show s a ≠ 0 by have := hs a; omega]
  · intro a i hi hi' x
    rw [point_inner hi hi']
    exact Sum.inr_ne_inl
  · intro a i b j hi hi' hj hj' heq
    rw [point_inner hi hi', point_inner hj hj'] at heq
    have h := Sum.inr.inj heq
    refine ⟨congrArg Sigma.fst h, ?_⟩
    have := congrArg (fun p : Σ a, Fin (s a - 1) => p.2.val) h
    change i-1 = j-1 at this
    omega
  · rintro (v | ⟨a, i⟩)
    · exact .inl ⟨v, rfl⟩
    · refine .inr ⟨a, i.val+1, Nat.succ_pos _, by omega, ?_⟩
      rw [point_inner (Nat.succ_pos _) (by omega)]
      rfl

/-- The equivalent coordinates on any concrete realization of the subdivision. -/
def locate (p : Subdivision e s G) : Vertices V s → W
  | .inl v => p.old v
  | .inr ⟨a, i⟩ => p.step a (i.val+1)

theorem locate_bijective (p : Subdivision e s G) : Function.Bijective p.locate := by
  constructor
  · rintro (v | ⟨a, i⟩) (w | ⟨b, j⟩) h
    · exact congrArg Sum.inl (p.old.injective h)
    · exact (p.fresh b _ (Nat.succ_pos _) (by omega) v h.symm).elim
    · exact (p.fresh a _ (Nat.succ_pos _) (by omega) w h).elim
    · obtain ⟨hab, hij⟩ := p.distinct a (i.val+1) b (j.val+1)
        (Nat.succ_pos _) (by omega) (Nat.succ_pos _) (by omega) h
      subst b
      have : i = j := Fin.ext (Nat.succ.inj hij)
      subst j
      rfl
  · intro x
    rcases p.vertices x with ⟨v, hv⟩ | ⟨a, i, h0, hi, h⟩
    · exact ⟨.inl v, hv⟩
    · refine ⟨.inr ⟨a, ⟨i-1, by omega⟩⟩, ?_⟩
      change p.step a (i-1+1) = x
      rwa [Nat.sub_add_cancel h0]

theorem vertex_count [Fintype V] [Fintype E] [Fintype W] (p : Subdivision e s G) :
    Fintype.card W = Fintype.card V + ∑ a, (s a - 1) := by
  rw [← Fintype.card_congr (Equiv.ofBijective p.locate p.locate_bijective)]
  simp [Vertices, Fintype.card_sum, Fintype.card_sigma]

theorem locate_point (p : Subdivision e s G) (a : E) (i : ℕ) (hi : i ≤ s a) :
    p.locate (point e s a i) = p.step a i := by
  by_cases h : i = 0
  · subst i; simp [point, locate, p.start]
  rcases lt_or_eq_of_le hi with h' | rfl
  · rw [point_inner (by omega) h']
    change p.step a (i-1+1) = p.step a i
    rw [Nat.sub_add_cancel (by omega)]
  · simp [point, h, locate, p.finish]

theorem unique_iso {H : SimpleGraph V} {e : EdgeNames H E} {s : E → ℕ}
    (hs : ∀ a, 3 ≤ s a) {G : SimpleGraph W} {W' : Type*} {G' : SimpleGraph W'}
    (p : Subdivision e s G) (q : Subdivision e s G') :
    ∃ f : G ≃g G', (∀ v, f (p.old v) = q.old v) ∧
      ∀ a i, i ≤ s a → f (p.step a i) = q.step a i := by
  have _ := hs
  let ep := Equiv.ofBijective p.locate p.locate_bijective
  let eqv := Equiv.ofBijective q.locate q.locate_bijective
  let f := ep.symm.trans eqv
  have transport (x : Vertices V s) : f (p.locate x) = q.locate x :=
    congrArg eqv (ep.symm_apply_apply x)
  have along (a : E) (i : ℕ) (hi : i ≤ s a) : f (p.step a i) = q.step a i := by
    simpa only [p.locate_point a i hi, q.locate_point a i hi] using transport (point e s a i)
  have adj {x y : W} : G'.Adj (f x) (f y) ↔ G.Adj x y := by
    rw [p.edges, q.edges]
    apply exists_congr; intro a
    apply exists_congr; intro i
    apply and_congr_right; intro hi
    rw [← along a i hi.le, ← along a _ hi]
    simp only [f.injective.eq_iff]
  exact ⟨⟨f, adj⟩, fun v => transport (.inl v), along⟩

variable (p : Subdivision e s G)

theorem step_adj (a : E) (i : ℕ) (hi : i < s a) :
    G.Adj (p.step a i) (p.step a (i+1)) :=
  (p.edges _ _).mpr ⟨a, i, hi, .inl ⟨rfl, rfl⟩⟩

/-- One internal endpoint already identifies its entire path. -/
theorem index_of_inner {a b : E} {i j : ℕ} (hi : 0 < i) (hi' : i < s a)
    (hj : j ≤ s b) (h : p.step a i = p.step b j) : a = b ∧ i = j := by
  by_cases hz : j = 0
  · rw [hz, p.start] at h
    exact (p.fresh a i hi hi' _ h).elim
  rcases lt_or_eq_of_le hj with hj' | hj'
  · exact p.distinct _ _ _ _ hi hi' (by omega) hj' h
  · rw [hj', p.finish] at h
    exact (p.fresh a i hi hi' _ h).elim

theorem step_inj {a : E} {i j : ℕ} (hi : i ≤ s a) (hj : j ≤ s a)
    (h : p.step a i = p.step a j) : i = j := by
  by_cases h1 : 0 < i ∧ i < s a
  · exact (p.index_of_inner h1.1 h1.2 hj h).2
  by_cases h2 : 0 < j ∧ j < s a
  · exact (p.index_of_inner h2.1 h2.2 hi h.symm).2.symm
  rcases show i = 0 ∨ i = s a by omega with rfl | rfl <;>
    rcases show j = 0 ∨ j = s a by omega with rfl | rfl
  · rfl
  · rw [p.start, p.finish] at h
    exact ((e.adj a).ne (p.old.injective h)).elim
  · rw [p.start, p.finish] at h
    exact ((e.adj a).ne (p.old.injective h.symm)).elim
  · rfl

theorem inner_neighbors {a : E} {i : ℕ} {y : W} (hi : 0 < i) (hi' : i < s a)
    (h : G.Adj (p.step a i) y) :
    y = p.step a (i-1) ∨ y = p.step a (i+1) := by
  obtain ⟨b, j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (p.edges _ _).mp h
  · obtain ⟨rfl, rfl⟩ := p.index_of_inner hi hi' hj.le h1.symm
    exact .inr h2.symm
  · obtain ⟨rfl, he⟩ := p.index_of_inner hi hi' hj h2.symm
    rw [he]
    exact .inl h1.symm

theorem old_neighbors {x : V} {y : W} (h : G.Adj (p.old x) y) :
    ∃ a, (x = e.left a ∧ y = p.step a 1) ∨
      (x = e.right a ∧ y = p.step a (s a-1)) := by
  obtain ⟨a, i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (p.edges _ _).mp h
  · have hz : i = 0 := by
      by_contra hh
      exact p.fresh a i (by omega) hi _ h1
    subst i
    rw [p.start] at h1
    exact ⟨a, .inl ⟨p.old.injective h1.symm, h2.symm⟩⟩
  · have hf : i+1 = s a := by
      by_contra hh
      exact p.fresh a _ (Nat.succ_pos i) (by omega) _ h2
    rw [hf, p.finish] at h2
    exact ⟨a, .inr ⟨p.old.injective h2.symm, by rwa [← hf, Nat.add_sub_cancel, eq_comm]⟩⟩

theorem same_edge (hs : ∀ a, 3 ≤ s a) {a b : E} {i j : ℕ}
    (hi : i < s a) (hj : j < s b)
    (h : s(p.step a i, p.step a (i+1)) = s(p.step b j, p.step b (j+1))) :
    a = b ∧ i = j := by
  have hab : a = b := by
    have ha := hs a
    rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · by_cases hz : i = 0
      · exact (p.index_of_inner (Nat.succ_pos i) (by omega) hj h2).1
      · exact (p.index_of_inner (by omega) hi hj.le h1).1
    · by_cases hz : i = 0
      · exact (p.index_of_inner (Nat.succ_pos i) (by omega) hj.le h2).1
      · exact (p.index_of_inner (by omega) hi hj h1).1
  subst b
  refine ⟨rfl, ?_⟩
  rcases Sym2.eq_iff.mp h with h | h
  · exact p.step_inj hi.le hj.le h.1
  · have := p.step_inj hi.le hj h.1
    have := p.step_inj hi hj.le h.2
    omega

def edgeNames (hs : ∀ a, 3 ≤ s a) : EdgeNames G (Σ a, Fin (s a)) where
  left k := p.step k.1 k.2.val
  right k := p.step k.1 (k.2.val+1)
  adj k := p.step_adj _ _ k.2.isLt
  cover x y h := by
    obtain ⟨a, i, hi, ha⟩ := (p.edges x y).mp h
    exact ⟨⟨a, ⟨i, hi⟩⟩, ha⟩
  unique := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    obtain ⟨rfl, he⟩ := p.same_edge hs i.isLt j.isLt (Sym2.eq_iff.mpr h)
    exact congrArg (Sigma.mk a) (Fin.ext he)
theorem edge_count [Fintype E] [Fintype W] (hs : ∀ a, 3 ≤ s a)
    (p : Subdivision e s G) :
    edgeCount G = ∑ a, s a := by
  rw [← (p.edgeNames hs).card, Fintype.card_sigma]
  simp

end Subdivision
end
end WienerOrientations
