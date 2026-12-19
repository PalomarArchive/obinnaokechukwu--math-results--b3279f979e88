module

public import WienerOrientations.Minimum

@[expose] public section

/-! §6. The local implication used in the historical HSY comparison.
The NAE instance and its reachability theorem are external inputs here;
the odd-subdivision reduction does not use this comparison. -/
namespace WienerOrientations.Historical
set_option autoImplicit false
variable {V : Type*} {D : Digraph V} {G : SimpleGraph V}

def mixed (D : Digraph V) (v : V) : Prop :=
  (∃ u, D.Adj u v) ∧ (∃ w, D.Adj v w)

/-- No two vertices having both an incoming and outgoing edge are adjacent. -/
def isolated (D : Digraph V) : Prop :=
  ∀ u v, D.Adj u v → mixed D u → ¬ mixed D v

theorem isolated_iff (D : Digraph V) :
    isolated D ↔ ∀ x y n, reachesIn D x y n → n ≤ 2 := by
  constructor
  · intro hi x y n h
    by_contra! hgt
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
    obtain ⟨u,hx,v,hu,z,hv,_⟩ := h
    exact hi u v hu ⟨⟨x,hx⟩,⟨v,hu⟩⟩ ⟨⟨u,hu⟩,⟨z,hv⟩⟩
  · rintro h u v a ⟨⟨x,hx⟩,_⟩ ⟨_,⟨y,hy⟩⟩
    have hh := h x y 3 ⟨u,hx,v,a,y,hy,rfl⟩
    omega

private theorem has_shortest {x y : V} (h : 0 < distance D x y) :
    reachesIn D x y (distance D x y) := by
  exact Nat.sInf_mem (Nat.nonempty_of_pos_sInf h)

theorem short_distances (h : isolated D) (x y : V) : distance D x y ≤ 2 := by
  by_cases hpos : 0 < distance D x y
  · exact (isolated_iff D).mp h _ _ _ (has_shortest hpos)
  omega

variable [Fintype V]

theorem reach_to_wiener {a : ℕ} (lower : ∀ A, Orients G A → edgeCount G + a ≤ reachableCount A)
    (yes : ∃ A, Orients G A ∧ reachableCount A = edgeCount G + a ∧ isolated A) :
    minimum G = edgeCount G + 2*a := by
  obtain ⟨D,hD,he,hi⟩ := yes
  have hc := (reachability_equality hD).mpr (short_distances hi)
  have hu : minimum G ≤ wiener D := Nat.sInf_le
    (s := {n | ∃ A, Orients G A ∧ wiener A = n}) ⟨D,hD,rfl⟩
  obtain ⟨A,hA,ha⟩ := minimum_attained G
  have hl := lower A hA
  have hr := reachability_lower hA
  omega

theorem reach_exclusion {a : ℕ} (no : ∀ A, Orients G A → edgeCount G + a < reachableCount A) :
    edgeCount G + 2*a < minimum G := by
  obtain ⟨A,hA,ha⟩ := minimum_attained G
  have hl := no A hA
  have hr := reachability_lower hA
  omega

end WienerOrientations.Historical
