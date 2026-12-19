module

public import WienerOrientations.Host
public import WienerOrientations.FourCycle

@[expose] public section

/-! A directed four-cycle survives in both minimizers (Corollary 5.1). -/
namespace WienerOrientations

open WienerOrientations.Small

theorem cycle_gap (b k : ℕ) (hb : 0 < b) (hk : 0 < k) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      G.Colorable 3 ∧ vertexConnected G k ∧ G.diam = 2 ∧
      ∀ D : Digraph W, Orients G D → acyclic D → minimum G + b ≤ wiener D := by
  obtain ⟨W,inst,G,e,D,hk',hd,hχ,_,_,_,ha,_,_,hg⟩ :=
    forcing C4 clock clock_orients clock_edge b k hb hk
  have hh : G.Colorable 3 := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable,hχ,clock_two]
    norm_num
  have cycle : reachesIn D (e 0) (e 0) 4 :=
    ⟨e 1,(ha 0 1).mpr rfl, e 2,(ha 1 2).mpr rfl,
      e 3,(ha 2 3).mpr rfl, e 0,(ha 3 0).mpr rfl,rfl⟩
  refine ⟨W,inst,G,hh,hk',hd,?_⟩
  intro A hA ht
  apply hg A hA
  · rintro rfl
    exact ht (e 0) 3 cycle
  · rintro rfl
    exact ht (e 0) 3 (reaches_reverse.mpr cycle)

end WienerOrientations
