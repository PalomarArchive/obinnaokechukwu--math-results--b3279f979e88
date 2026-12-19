module

public import WienerOrientations.Paths
public import WienerOrientations.Minimum
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Corollary 6.2: a finite verifier. Check all BFS levels by local conditions,
not by trusting a reported objective. Count scalar tests in the actual loops. -/
namespace WienerOrientations
namespace Verification

open Finset
variable {V : Type*} [Fintype V]

/-- The matrix entry n is a sentinel for unreachable pairs. -/
abbrev Levels (V : Type*) [Fintype V] := V → V → Fin (Fintype.card V + 1)

structure Certificate (V : Type*) [Fintype V] where
  arcs : V → V → Bool
  color : V → Fin 3
  d : Levels V

def digraph (c : Certificate V) : Digraph V where
  Adj x y := c.arcs x y = true

/-- A certificate verifier evaluates logical tests, not an exhaustive search
over certificates. Count all constant-arity local predicates, allowing no early exits. -/
structure Check where
  passed : Bool
  count : ℕ

def test (p : Prop) [Decidable p] : Check := ⟨decide p,1⟩
def both (a b : Check) : Check := ⟨a.passed && b.passed, a.count+b.count⟩
def either (a b : Check) : Check := ⟨a.passed || b.passed, a.count+b.count⟩
def every {A : Type*} [Fintype A] (f : A → Check) : Check :=
  ⟨decide (∀ i, (f i).passed = true), ∑ i, (f i).count⟩
def someOne {A : Type*} [Fintype A] (f : A → Check) : Check :=
  ⟨decide (∃ i, (f i).passed = true), ∑ i, (f i).count⟩
def negate (a : Check) : Check := ⟨!a.passed, a.count⟩

def levelsCorrect (D : Digraph V) (d : Levels V) : Prop :=
  (∀ x, (d x x).val = 0) ∧
  (∀ x y z, D.Adj x z → (d x y).val ≤ (d z y).val + 1) ∧
  (∀ x y, x ≠ y → (d x y).val < Fintype.card V →
    ∃ z, D.Adj x z ∧ (d x y).val = (d z y).val + 1)

def bfs [DecidableEq V] (c : Certificate V) : Check :=
  both (every fun x => test ((c.d x x).val = 0))
    (both (every fun x => every fun y => every fun z =>
        either (test (c.arcs x z = false)) (test ((c.d x y).val ≤ (c.d z y).val+1)))
      (every fun x => every fun y =>
        either (either (test (x = y)) (test (Fintype.card V ≤ (c.d x y).val)))
          (someOne fun z => both (test (c.arcs x z = true))
            (test ((c.d x y).val = (c.d z y).val+1)))))

def value (d : Levels V) : ℕ :=
  ∑ x, ∑ y, if (d x y).val < Fintype.card V then (d x y).val else 0

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def validEdges (c : Certificate V) : Check :=
  every fun x => every fun y =>
    both (test (G.Adj x y ↔ c.arcs x y = true ∨ c.arcs y x = true))
      (both (test (c.arcs x y = true → ¬ c.arcs y x = true))
        (test (G.Adj x y → c.color x ≠ c.color y)))

def girth (g : ℕ) : Check :=
  every fun k : Fin g => every fun f : Fin k.val → V =>
    either (test (k.val ≤ 2)) (negate (every fun i => every fun j =>
      both (test (f i = f j → i = j))
        (test ((SimpleGraph.cycleGraph k.val).Adj i j → G.Adj (f i) (f j)))))

def verify (g t : ℕ) (c : Certificate V) : Check :=
  both (both (validEdges G c) (girth G g))
    (both (bfs c) ⟨decide (value c.d ≤ t), Fintype.card V ^ 2 + 1⟩)

private theorem both_iff (a b : Check) :
    (both a b).passed = true ↔ a.passed = true ∧ b.passed = true := by simp [both]
private theorem either_iff (a b : Check) :
    (either a b).passed = true ↔ a.passed = true ∨ b.passed = true := by simp [either]
private theorem negate_iff (a : Check) :
    (negate a).passed = true ↔ ¬a.passed = true := by simp [negate]
private theorem test_iff (p : Prop) [Decidable p] :
    (test p).passed = true ↔ p := by simp [test]
private theorem every_iff {A : Type*} [Fintype A] (f : A → Check) :
    (every f).passed = true ↔ ∀ a, (f a).passed = true := by simp [every]
private theorem someOne_iff {A : Type*} [Fintype A] (f : A → Check) :
    (someOne f).passed = true ↔ ∃ a, (f a).passed = true := by simp [someOne]

private theorem girth_iff' (g : ℕ) :
    (girth G g).passed = true ↔ (g : ℕ∞) ≤ G.egirth := by
  simp only [girth, every_iff, either_iff, test_iff, negate_iff, both_iff]
  rw [SimpleGraph.le_egirth]
  constructor
  · intro h v c hc
    apply ENat.natCast_le_natCast.mpr
    by_contra! hl
    have ht : 2 < c.length := hc.three_le_length
    obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff ht).mpr ⟨v, c, hc, rfl⟩
    apply (h ⟨c.length,hl⟩ f).resolve_left (not_le.mpr ht)
    exact fun _ _ => ⟨fun he => f.injective he, fun ha => f.toHom.map_rel' ha⟩
  · intro h k f
    by_cases hk : k.val ≤ 2
    · exact .inl hk
    right
    intro hh
    have ht := lt_of_not_ge hk
    obtain ⟨v,c,hc,he⟩ := (SimpleGraph.cycleGraph_isContained_iff ht).mp
      ⟨⟨⟨f,fun {i j} => (hh i j).2⟩,fun {i j} => (hh i j).1⟩⟩
    have := ENat.natCast_le_natCast.mp (h v c hc)
    omega

omit [DecidableEq V] in
private theorem edges_iff (c : Certificate V) :
    (validEdges G c).passed = true ↔
      Orients G (digraph c) ∧ (∀ x y, G.Adj x y → c.color x ≠ c.color y) := by
  simp only [validEdges, every_iff, both_iff, test_iff]
  constructor
  · intro h
    exact ⟨⟨fun x y => (h x y).1,fun {x y} => (h x y).2.1⟩,fun x y => (h x y).2.2⟩
  · rintro ⟨hd,hc⟩ x y
    exact ⟨hd.support x y, hd.asymmetric, hc x y⟩

private theorem bfs_iff (c : Certificate V) :
    (bfs c).passed = true ↔ levelsCorrect (digraph c) c.d := by
  simp only [bfs, every_iff, both_iff, either_iff, someOne_iff, test_iff]
  constructor
  · rintro ⟨h0,ht,hp⟩
    refine ⟨h0, ?_, ?_⟩
    · intro x y z h
      change c.arcs x z = true at h
      exact (ht x y z).resolve_left (by simp [h])
    · intro x y hxy hlt
      exact (hp x y).resolve_left (not_or.mpr ⟨hxy, not_le.mpr hlt⟩)
  · rintro ⟨h0,ht,hp⟩
    refine ⟨h0, ?_, ?_⟩
    · intro x y z
      cases h : c.arcs x z
      · exact .inl rfl
      · exact .inr (ht x y z h)
    · intro x y
      by_cases hxy : x = y
      · exact .inl (.inl hxy)
      by_cases h : Fintype.card V ≤ (c.d x y).val
      · exact .inl (.inr h)
      exact .inr (hp x y hxy (lt_of_not_ge h))

theorem pass (g t : ℕ) (c : Certificate V) :
    (verify G g t c).passed = true ↔
      (Orients G (digraph c) ∧ (∀ x y, G.Adj x y → c.color x ≠ c.color y)) ∧
      (g : ℕ∞) ≤ G.egirth ∧ levelsCorrect (digraph c) c.d ∧ value c.d ≤ t := by
  simp only [verify, both_iff, edges_iff, girth_iff', bfs_iff, decide_eq_true_eq, and_assoc]

omit [DecidableEq V] in
private theorem level_lower {D : Digraph V} {d : Levels V} (h : levelsCorrect D d)
    {x y : V} {n : ℕ} (w : reachesIn D x y n) : (d x y).val ≤ n := by
  induction n generalizing x with
  | zero =>
    change x = y at w
    rw [w, h.1 y]
  | succ n ih =>
    obtain ⟨z,ha,hw⟩ := w
    exact (h.2.1 x y z ha).trans (Nat.succ_le_succ (ih hw))

omit [DecidableEq V] in
private theorem level_walk {D : Digraph V} {d : Levels V} (h : levelsCorrect D d)
    {x y : V} (hx : (d x y).val < Fintype.card V) : reachesIn D x y (d x y).val := by
  generalize hn : (d x y).val = n
  induction n generalizing x with
  | zero =>
    change x = y
    by_contra hne
    obtain ⟨z,_,hh⟩ := h.2.2 x y hne hx
    omega
  | succ n ih =>
    have hne : x ≠ y := by rintro rfl; have := h.1 x; omega
    obtain ⟨z,ha,hh⟩ := h.2.2 x y hne hx
    exact ⟨z,ha,ih (by omega) (by omega)⟩

omit [DecidableEq V] in
theorem score_sound {D : Digraph V} {d : Levels V} (h : levelsCorrect D d) :
    value d = wiener D := by
  unfold value wiener
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  split
  · next hx =>
    have hw := level_walk h hx
    exact le_antisymm (level_lower h (distance_attained ⟨_, hw⟩))
      (Nat.sInf_le (s := {k | reachesIn D x y k}) hw)
  · next hx =>
    symm
    apply distance_eq_zero_iff.mpr
    right
    intro hxy
    exact hx ((level_lower h (distance_attained hxy)).trans_lt (distance_lt_card D x y))

omit [DecidableEq V] in
theorem complete {D : Digraph V} :
    ∃ c : Certificate V, digraph c = D ∧ levelsCorrect D c.d := by
  classical
  let d : Levels V := fun x y =>
    if ∃ n, reachesIn D x y n then ⟨distance D x y, (distance_lt_card D x y).trans_le (Nat.le_succ _)⟩
    else ⟨Fintype.card V, Nat.lt_succ_self _⟩
  let c : Certificate V := ⟨fun x y => decide (D.Adj x y), fun _ => 0, d⟩
  have reached {x y : V} (h : ∃ n, reachesIn D x y n) :
      (d x y).val = distance D x y := by simp [d,h]
  have along (x y z : V) (ha : D.Adj x z) : (d x y).val ≤ (d z y).val + 1 := by
    by_cases hr : ∃ n, reachesIn D z y n
    · have hw : reachesIn D x y (distance D z y + 1) := ⟨z,ha,distance_attained hr⟩
      rw [reached ⟨_,hw⟩, reached hr]
      exact Nat.sInf_le (s := {k | reachesIn D x y k}) hw
    · simp only [d, hr, ite_false]
      exact (d x y).isLt.le
  refine ⟨c, ?_, ?_⟩
  · apply Digraph.ext
    funext x y
    simp [digraph,c]
  change levelsCorrect D d
  refine ⟨fun x => (reached ⟨0, rfl⟩).trans (distance_self D x), along, ?_⟩
  intro x y hne hx
  have hr : ∃ n, reachesIn D x y n := by
    by_contra h
    simp [d,h] at hx
  have hn : distance D x y ≠ 0 := fun h => (distance_eq_zero_iff.mp h).elim hne (fun hh => hh hr)
  have hw := distance_attained hr
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hk] at hw
  obtain ⟨z,ha,hz⟩ := hw
  have he := reached hr
  have he' := reached (show ∃ n, reachesIn D z y n from ⟨k,hz⟩)
  have hu : distance D z y ≤ k := Nat.sInf_le (s := {j | reachesIn D z y j}) hz
  have hl := along x y z ha
  exact ⟨z,ha,by omega⟩

theorem result (g t : ℕ) :
    (∃ c, (verify G g t c).passed = true) ↔
      G.Colorable 3 ∧ (g : ℕ∞) ≤ G.egirth ∧ minimum G ≤ t := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨⟨hd, hcol⟩, hg, hl, hv⟩ := (pass G g t c).mp hc
    rw [score_sound hl] at hv
    refine ⟨⟨SimpleGraph.Coloring.mk c.color (fun {x y} => hcol x y)⟩, hg, ?_⟩
    exact (Nat.sInf_le (s := {n | ∃ D, Orients G D ∧ wiener D = n})
      ⟨digraph c, hd, rfl⟩).trans hv
  · rintro ⟨⟨col⟩,hg,ht⟩
    obtain ⟨D,hd,he⟩ := minimum_attained G
    obtain ⟨c,rfl,hl⟩ := complete (D := D)
    refine ⟨{c with color := col}, (pass G g t _).mpr ⟨⟨hd,?_⟩,hg,hl,?_⟩⟩
    · exact fun x y h => col.valid h
    · exact (score_sound hl).le.trans (he.le.trans ht)


/-- At most n^k maps are tried at each k<g, at two local tests per ordered pair
of indices and one length check. This is polynomial only for fixed g. -/
theorem girth_bound (g : ℕ) :
    (girth G g).count ≤ g*(Fintype.card V+1)^g*(1+2*g^2) := by
  simp only [girth, every, either, test, negate, both, sum_const, card_univ,
    Fintype.card_fin, Fintype.card_fun, smul_eq_mul]
  rw [Nat.mul_assoc g]
  apply le_trans (sum_le_card_nsmul _ _ ((Fintype.card V+1)^g*(1+2*g^2)) _)
  · simp
  intro k _
  apply Nat.mul_le_mul
  · exact (Nat.pow_le_pow_left (Nat.le_succ _) k.val).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) k.isLt.le)
  · have hk := Nat.mul_le_mul k.isLt.le k.isLt.le
    rw [pow_two]
    calc
      _ = 1 + 2*(k.val*k.val) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _

/-- Upper bound on the actual finite checks. An edge-table condition, an array
comparison, or a single score cell costs one local predicate visit. -/
theorem test_bound (g t : ℕ) (c : Certificate V) :
    let n := Fintype.card V
    (verify G g t c).count ≤
      4*n^3 + 6*n^2 + n + 1 + g*(n+1)^g*(1+2*g^2) := by
  have hb := girth_bound G g
  have h₁ : (validEdges G c).count = 3*(Fintype.card V)^2 := by
    simp only [validEdges, every, both, test, sum_const, card_univ, smul_eq_mul]
    ring
  have h₂ : (bfs c).count = 4*(Fintype.card V)^3 + 2*(Fintype.card V)^2 + Fintype.card V := by
    simp only [bfs, every, someOne, either, both, test, sum_const, card_univ, smul_eq_mul]
    ring
  simp only [verify, both, h₁, h₂]
  omega

end Verification
end WienerOrientations
