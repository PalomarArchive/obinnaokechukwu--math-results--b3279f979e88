module

public import WienerOrientations.SmallTable
public import WienerOrientations.Host

@[expose] public section

/-! Section 5: the explicit 18,496-vertex example. -/
namespace WienerOrientations.Small
noncomputable section
open Routes Finset
open scoped Classical

abbrev Example := Layers.Vertex (Vertex mini 8) (pCount mini) 1842 true

def graph : SimpleGraph Example := Layers.host (B mini 8 clock) (rank mini 8) 1842 true
def winner : Digraph Example := Layers.extend (rank mini 8) 1842 true (expand mini 8 clock)

theorem example_size : Fintype.card Example = 18496 := by
  have hs : Fintype.card (Layers.Block (pCount mini) true) = 9 := by
    rw [mini_layers]
    decide +kernel
  change Fintype.card (Vertex mini 8 ⊕ ((Layers.Block (pCount mini) true × Fin 1842) ⊕ Fin 1842)) = _
  rw [Fintype.card_sum,mini_count,Fintype.card_sum,Fintype.card_prod,hs,Fintype.card_fin]

theorem explicit_example :
    Orients graph winner ∧ winner ≠ reverse winner ∧
    excess winner = 3681 ∧ wiener winner = minimum graph ∧
    (∀ A, Orients graph A → (wiener A = minimum graph ↔ A = winner ∨ A = reverse winner)) ∧
    (∀ A, Orients graph A → wiener A = minimum graph → ¬ acyclic A) := by
  have ho := orients_expand mini 8 clock_orients clock_orients
  have hf := forward_expand mini 8 clock
  have ht : excess (expand mini 8 clock) + 1 ≤ 2*(1842-1) := by rw [small_clock]
  have hm : ∀ U, Orients (B mini 8 clock) U →
      Layers.forward (rank mini 8) U → U ≠ expand mini 8 clock →
        excess (expand mini 8 clock) + 1 ≤ excess U := by
    intro U hU hw hn
    obtain ⟨D,hD,rfl⟩ := expand_of_forward mini 8 clock_orients hU hw
    have hd : D ≠ clock := by rintro rfl; exact hn rfl
    rw [small_clock]
    exact le_trans (by decide : 3681 + 1 ≤ 3697) (small_gap hD hd)
  obtain ⟨hmin,hwin,_⟩ := Layers.winners (dropFirst:=true) _ _ _
    (by decide) (by intro;decide) (by decide) (by decide) ho hf ht hm
  obtain ⟨hw,he,_⟩ := Layers.extension_preserves ho hf 1842 true
  let v : Fin 4 → Example := fun i => Layers.base (old i)
  have a (i : Fin 4) : winner.Adj (v i) (v (i+1)) :=
    (old_arc mini 8 clock i (i+1)).mpr rfl
  have cy : reachesIn winner (v 0) (v 0) 4 :=
    ⟨v 1,a 0,v 2,a 1,v 3,a 2,v 0,a 3,rfl⟩
  have distinct : winner ≠ reverse winner := by
    intro h
    have ar : (reverse winner).Adj (v 0) (v 1) := by rw [← h]; exact a 0
    exact hw.asymmetric (a 0) ar
  refine ⟨hw,distinct,he.trans small_clock,hmin,hwin,?_⟩
  intro A hA eq
  rcases (hwin A hA).mp eq with rfl|rfl
  · exact fun ac => ac (v 0) 3 cy
  · exact fun ac => ac (v 0) 3 (reaches_reverse.mpr cy)

end
end WienerOrientations.Small
