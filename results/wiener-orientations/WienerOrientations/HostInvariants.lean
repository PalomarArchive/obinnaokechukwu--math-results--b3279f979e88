module

public import WienerOrientations.Layers
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

/-! The three undirected host invariants used in Section 4. -/
namespace WienerOrientations
variable {V : Type*} [Fintype V]

/-- The graph has order greater than k and stays connected after deletion
of any set of fewer than k vertices. -/
def vertexConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧
    ∀ s : Finset V, s.card < k → (G.induce {v | v ∉ s}).Connected

namespace Layers
variable {p N k : ℕ} (B : SimpleGraph V) (rank : V → Fin p)

private def zeroSource (hp : 0 < p) (i : Fin N) : Vertex V p N false :=
  src (⟨⟨0,hp⟩, .inl rfl⟩, i)

/-- Restriction to B must use every color of a minimum palette.
A vertex in the first source block therefore forces one new color. -/
theorem host_chromatic (hp : 0 < p) (hN : 2 ≤ N) (he : ∃ x y, B.Adj x y) :
    (host B rank N false).chromaticNumber = B.chromaticNumber + 1 := by
  obtain ⟨v,_,_⟩ := he
  let q := B.chromaticNumber.toNat
  have hq : B.chromaticNumber = (q : ℕ∞) :=
    (ENat.natCast_toNat (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
      ⟨_,B.colorable_of_fintype⟩)).symm
  rw [hq, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  constructor
  · obtain ⟨c⟩ : B.Colorable q := B.colorable_chromaticNumber_of_fintype
    let paint : Vertex V p N false → Fin (q+1) :=
      Sum.elim (fun x => (c x).castSucc)
        (Sum.elim (fun _ => Fin.last q) (fun _ => (c v).castSucc))
    refine ⟨SimpleGraph.Coloring.mk paint ?_⟩
    rintro (x|s|t) (y|r|u) h <;> simp only [host, related] at h
    · exact (Fin.castSucc_injective q).ne (c.valid h)
    · exact Fin.castSucc_ne_last _
    · exact (Fin.castSucc_ne_last _).symm
    · exact (Fin.castSucc_ne_last _).symm
    · exact Fin.castSucc_ne_last _
  · rintro ⟨c⟩
    let r : B.Coloring (Fin q) := SimpleGraph.Coloring.mk (fun x => c (base x))
      (fun {x y} h => c.valid h)
    have hr : Function.Surjective r :=
      SimpleGraph.le_chromaticNumber_iff_forall_surjective.mp hq.ge r
    let w : Vertex V p N false := zeroSource hp ⟨0,by omega⟩
    obtain ⟨x,hx⟩ := hr (c w)
    exact c.valid (show (host B rank N false).Adj (base x) w from Nat.zero_le _) hx

private theorem via {U : Type*} {H : SimpleGraph U} {x y : U} (u : U)
    (a : H.Adj x u) (b : H.Adj y u) : H.edist x y ≤ 2 := by
  simpa using (SimpleGraph.Walk.cons a (.cons b.symm .nil)).edist_le

private theorem direct {U : Type*} {H : SimpleGraph U} {x y : U}
    (a : H.Adj x y) : H.edist x y ≤ 2 :=
  (SimpleGraph.edist_eq_one_iff_adj.mpr a).le.trans (by decide)

omit [Fintype V] in
theorem host_diameter (hp : 0 < p) (hN : 2 ≤ N)
    (htop : ∀ x i, rank x < i → ∃ y, i ≤ rank y ∧ B.Adj x y) :
    (host B rank N false).diam = 2 := by
  let H := host B rank N false
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  let w : Vertex V p N false := zeroSource hp i
  have hw (x : V) : H.Adj (base x) w := Nat.zero_le _
  have hs (x : V) (r : Source p N false) : H.edist (base x) (src r) ≤ 2 := by
    rcases le_or_gt r.1.val (rank x) with h|h
    · exact direct h
    obtain ⟨y,hy,hxy⟩ := htop x _ h
    exact via (base y) hxy hy
  have hu : H.ediam ≤ 2 := by
    apply SimpleGraph.ediam_le_of_edist_le
    rintro (x|s|t) (y|r|u)
    · exact via w (hw x) (hw y)
    · exact hs x r
    · exact via w (hw x) trivial
    · rw [SimpleGraph.edist_comm]
      exact hs y s
    · exact via (sink i) trivial trivial
    · exact direct trivial
    · exact via w trivial (hw y)
    · exact direct trivial
    · exact via w trivial trivial
  have hl : H.edist (sink i) (sink j) = 2 := by
    rw [SimpleGraph.edist_eq_two_iff]
    refine ⟨?_,fun h => h, w, (H.mem_commonNeighbors.mpr ⟨trivial,trivial⟩)⟩
    simp [sink, i, j, Fin.ext_iff]
  change H.ediam.toNat = 2
  have hd : H.ediam = 2 := le_antisymm hu (hl.ge.trans SimpleGraph.edist_le_ediam)
  rw [hd, ENat.toNat_ofNat]

theorem host_vertexConnected (hp : 0 < p) (hN : 2 ≤ N) (_hk : 0 < k) (hkn : k ≤ N) :
    vertexConnected (host B rank N false) k := by
  have hin : Function.Injective (sink : Fin N → Vertex V p N false) := by
    intro i j h
    simpa [sink] using h
  constructor
  · have h := Fintype.card_lt_of_injective_of_notMem sink hin
      (b := zeroSource hp ⟨0,by omega⟩) (by simp [zeroSource,sink,src])
    rw [Fintype.card_fin] at h
    exact hkn.trans_lt h
  · intro s hs
    have survive (f : Fin N → Vertex V p N false) (hf : Function.Injective f) :
        ∃ i, f i ∉ s := by
      by_contra! h
      have he := Finset.card_le_card_of_injOn (s := Finset.univ) (t := s)
        f (fun i _ => h i) hf.injOn
      rw [Finset.card_univ,Fintype.card_fin] at he
      omega
    obtain ⟨i,hi⟩ := survive (zeroSource hp) (by
      intro a b h
      simpa [zeroSource,src] using h)
    obtain ⟨j,hj⟩ := survive sink hin
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨⟨zeroSource hp i,hi⟩,?_⟩
    rintro ⟨x|r|t,h⟩
    · apply SimpleGraph.Adj.reachable
      exact Nat.zero_le _
    · apply SimpleGraph.Reachable.trans (v := ⟨sink j,hj⟩)
      · exact SimpleGraph.Adj.reachable trivial
      · exact SimpleGraph.Adj.reachable trivial
    · exact SimpleGraph.Adj.reachable trivial

end Layers
end WienerOrientations
