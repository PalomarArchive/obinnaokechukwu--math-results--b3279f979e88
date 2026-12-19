module

public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-! Minimum directed walk lengths and their behavior under reversal (§1). -/
namespace WienerOrientations

noncomputable section

variable {V : Type*} {G : SimpleGraph V} {D : Digraph V} {x y z : V} {n : ℕ}

/-- Exactly one direction per undirected edge, no other arcs. -/
structure Orients (G : SimpleGraph V) (D : Digraph V) : Prop where
  support : ∀ x y, G.Adj x y ↔ D.Adj x y ∨ D.Adj y x
  asymmetric : ∀ {x y}, D.Adj x y → ¬D.Adj y x

def reverse (D : Digraph V) : Digraph V where
  Adj x y := D.Adj y x

/-- Existence of a directed walk with exactly n steps; the zeroth power is equality. -/
def reachesIn (D : Digraph V) (x y : V) : ℕ → Prop
  | 0 => x = y
  | n+1 => ∃ z, D.Adj x z ∧ reachesIn D z y n

/-- The empty set of feasible lengths has natural infimum zero. -/
def distance (D : Digraph V) (x y : V) : ℕ := sInf {n | reachesIn D x y n}

theorem reverse_reverse (D : Digraph V) : reverse (reverse D) = D := by
  rfl

theorem Orients.reverse_dir (h : Orients G D) : Orients G (reverse D) := by
  constructor
  · intro u v
    exact (h.support u v).trans or_comm
  · exact fun a b => h.asymmetric b a

theorem reaches_snoc (h : reachesIn D x y n) (a : D.Adj y z) :
    reachesIn D x z (n+1) := by
  induction n generalizing x with
  | zero =>
      change x = y at h
      subst x
      exact ⟨z, a, rfl⟩
  | succ n ih =>
      obtain ⟨u, hu, hv⟩ := h
      exact ⟨u, hu, ih hv⟩

theorem reaches_reverse : reachesIn (reverse D) x y n ↔ reachesIn D y x n := by
  have step : ∀ {A : Digraph V} {u v : V} {k}, reachesIn A u v k → reachesIn (reverse A) v u k := by
    intro A u v k
    induction k generalizing u with
    | zero =>
        intro eq
        exact Eq.symm eq
    | succ k ih =>
        rintro ⟨z, hz, ht⟩
        exact reaches_snoc (ih ht) hz
  constructor <;> exact step

theorem distance_reverse : distance (reverse D) x y = distance D y x := by
  unfold distance
  congr 1
  ext n
  exact reaches_reverse

theorem distance_self (D : Digraph V) (x : V) : distance D x x = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  exact rfl

theorem distance_eq_zero_iff : distance D x y = 0 ↔ x = y ∨ ¬ ∃ n, reachesIn D x y n := by
  rw [distance, Nat.sInf_eq_zero, ← Set.not_nonempty_iff_eq_empty]
  rfl

theorem distance_eq_one_iff (h : Orients G D) : distance D x y = 1 ↔ D.Adj x y := by
  constructor
  · intro hone
    have hw : reachesIn D x y (distance D x y) :=
      Nat.sInf_mem (Nat.nonempty_of_pos_sInf (show 0 < distance D x y from by omega))
    rw [hone] at hw
    obtain ⟨u, ha, heq⟩ := hw
    change u = y at heq
    exact heq ▸ ha
  · intro ha
    have hw : reachesIn D x y 1 := ⟨y, ha, rfl⟩
    have upper : distance D x y ≤ 1 := Nat.sInf_le (s := {k | reachesIn D x y k}) hw
    have ne : distance D x y ≠ 0 := by
      intro h0
      rcases distance_eq_zero_iff.mp h0 with eq | hn
      · subst x
        exact h.asymmetric ha ha
      · exact hn ⟨1, hw⟩
    omega

theorem distance_two (h : Orients G D) (a : D.Adj x z) (b : D.Adj z y)
    (c : ¬G.Adj x y) : distance D x y = 2 := by
  have hw : reachesIn D x y 2 := ⟨z, a, y, b, rfl⟩
  have upper : distance D x y ≤ 2 := Nat.sInf_le (s := {k | reachesIn D x y k}) hw
  have positive : distance D x y ≠ 0 := by
    intro h0
    rcases distance_eq_zero_iff.mp h0 with eq | hn
    · subst x
      exact h.asymmetric a b
    · exact hn ⟨2, hw⟩
  have notOne : distance D x y ≠ 1 := fun he =>
    c ((h.support x y).mpr (.inl ((distance_eq_one_iff h).mp he)))
  omega

end
end WienerOrientations
