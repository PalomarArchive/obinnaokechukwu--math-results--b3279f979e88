module

public import PositiveSquareEnergy.CycleSplitData
public import PositiveSquareEnergy.CycleSides
public import PositiveSquareEnergy.CutConnectivity

@[expose] public section

/-!
# Separating two vertex-disjoint cycles at a bridge

The first edge of a shortest connector is a bridge. The component of
its initial vertex and its complement give the two unicyclic sides.
-/

namespace PositiveSquareEnergy.ExactlyTwoCycles

open Finset SimpleGraph

section BridgeLemmas

variable {V : Type*} {G : SimpleGraph V} {x y : V} {p : G.Walk x x} {q : G.Walk y y}

private theorem first_bridge (h : ExactlyTwoCycles G) (hc : G.Connected)
    (hp : p.IsCycle) (hq : q.IsCycle) (hne : p.edgeSet ≠ q.edgeSet)
    (hd : ∀ v ∈ p.support, v ∉ q.support) :
    ∃ a b z, a ∈ p.support ∧ z ∈ q.support ∧ G.Adj a b ∧ G.IsBridge s(a, b) ∧
      (G.deleteEdges {s(a, b)}).Reachable b z := by
  classical
  let D (n : ℕ) := ∃ a ∈ p.support, ∃ z ∈ q.support,
    ∃ r : G.Walk a z, r.IsPath ∧ r.length = n
  have hex : ∃ n, D n := by
    obtain ⟨r, hr⟩ := hc.exists_isPath x y
    exact ⟨_, x, p.start_mem_support, y, q.start_mem_support, r, hr, rfl⟩
  obtain ⟨a, ha, z, hz, r, hr, hlen⟩ := Nat.find_spec hex
  have hn : ¬r.Nil := Walk.not_nil_of_ne (fun heq => hd a ha (heq.symm ▸ hz))
  have hb : r.snd ∉ p.support := by
    intro hmem
    have hl : r.tail.length < Nat.find hex := by
      rw [← hlen, ← Walk.length_tail_add_one hn]
      exact Nat.lt_succ_self _
    exact Nat.find_min hex hl ⟨_, hmem, z, hz, r.tail, hr.tail, rfl⟩
  have hadj := Walk.adj_snd hn
  have hbridge := (h.isBridge_iff ⟨x, p, hp, rfl⟩ ⟨y, q, hq, rfl⟩ hne
    (G.mem_edgeSet.mpr hadj)).mpr
    ⟨fun he => hb (p.snd_mem_support_of_mem_edges he),
      fun he => hd a ha (q.fst_mem_support_of_mem_edges he)⟩
  have htail : a ∉ r.tail.support := by
    have hs := hr.support_nodup
    rw [← Walk.cons_support_tail hn] at hs
    exact (List.nodup_cons.mp hs).1
  have havoid : ∀ e ∈ r.tail.edges, e ∉ ({s(a, r.snd)} : Set (Sym2 V)) := by
    intro e he hmem
    have heq : e = s(a, r.snd) := hmem
    exact htail (r.tail.fst_mem_support_of_mem_edges (heq ▸ he))
  exact ⟨a, r.snd, z, ha, hz, hadj, hbridge, (r.tail.toDeleteEdges _ havoid).reachable⟩

private theorem reachable_on_cycle_after_bridge {a v : V} {e : Sym2 V}
    (hp : p.IsCycle) (hb : G.IsBridge e) (ha : a ∈ p.support) (hv : v ∈ p.support) :
    (G.deleteEdges {e}).Reachable a v := by
  classical
  let r := p.rotate a ha
  have hr : r.IsCycle := hp.rotate ha
  have hv' : v ∈ r.support := (p.mem_support_rotate_iff a ha).mpr hv
  have havoid : ∀ g ∈ (r.takeUntil v hv').edges, g ∉ ({e} : Set (Sym2 V)) := by
    intro g hg hmem
    have heq : g = e := hmem
    exact hb.notMem_edges_of_isCycle hr (heq ▸ r.edges_takeUntil_subset_edges hv' hg)
  exact ((r.takeUntil v hv').toDeleteEdges _ havoid).reachable

variable [DecidableEq V]

private theorem connected_of_one_boundary (hc : G.Connected) {L : Finset V} {a : V}
    (ha : a ∈ L) (hb : ∀ i ∈ L, ∀ j ∉ L, G.Adj i j → i = a) :
    (G.induce (L : Set V)).Connected := by
  have hcut : CutSide G a (L.erase a) := by
    refine ⟨notMem_erase _ _, ?_⟩
    intro i hi j hij
    by_cases he : j = a
    · exact Or.inr he
    obtain ⟨hne, hi'⟩ := mem_erase.mp hi
    have hj : j ∈ L := Classical.byContradiction fun hj => hne (hb _ hi' _ hj hij)
    exact Or.inl (mem_erase.mpr ⟨he, hj⟩)
  have hs := hcut.connected_insert hc
  rw [insert_erase ha] at hs
  exact hs

end BridgeLemmas

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} {p : G.Walk x x} {q : G.Walk y y}

/-- The disjoint-cycle case in the proof of `prop:two`, with the locations of both cycles. -/
theorem bridge_split_of_disjoint (h : ExactlyTwoCycles G) (hc : G.Connected)
    (hp : p.IsCycle) (hq : q.IsCycle) (hne : p.edgeSet ≠ q.edgeSet)
    (hd : ∀ v ∈ p.support, v ∉ q.support) :
    ∃ L R a b, CycleBridgeSplit G L R a b ∧ G.IsBridge s(a, b) ∧ a ∈ p.support ∧
      (∀ v ∈ p.support, v ∈ L) ∧ (∀ v ∈ q.support, v ∈ R) := by
  classical
  obtain ⟨a, b, z, ha, hz, hab, hb, hbz⟩ := h.first_bridge hc hp hq hne hd
  let H := G.deleteEdges {s(a, b)}
  let L := univ.filter fun v => H.Reachable a v
  let R := univ \ L
  have left (v : V) : v ∈ L ↔ H.Reachable a v := by simp [L]
  have right (v : V) : v ∈ R ↔ v ∉ L := by simp [R]
  have hl : a ∈ L := (left a).mpr Reachable.rfl
  have hr : b ∈ R := (right b).mpr fun he => (SimpleGraph.isBridge_iff.mp hb) ((left b).mp he)
  have cross (i : V) (hi : i ∈ L) (j : V) (hj : j ∈ R) (hij : G.Adj i j) :
      i = a ∧ j = b := by
    have he : s(i, j) = s(a, b) := by
      by_contra hne
      have hij' : H.Adj i j := deleteEdges_adj.mpr ⟨hij, hne⟩
      exact (right j).mp hj ((left j).mpr (((left i).mp hi).trans hij'.reachable))
    exact (Sym2.eq_iff.mp he).resolve_right fun hswap =>
      (right j).mp hj (hswap.2.symm ▸ hl)
  have hcL : (G.induce (L : Set V)).Connected :=
    connected_of_one_boundary hc hl fun i hi j hj hij => (cross i hi j ((right j).mpr hj) hij).1
  have hcR : (G.induce (R : Set V)).Connected := by
    apply connected_of_one_boundary hc hr
    intro i hi j hj hij
    have hj' : j ∈ L := Classical.byContradiction fun hj' => hj ((right j).mpr hj')
    exact (cross j hj' i hi hij.symm).2
  have hL (v : V) (hv : v ∈ p.support) : v ∈ L :=
    (left v).mpr (reachable_on_cycle_after_bridge hp hb ha hv)
  have hR (v : V) (hv : v ∈ q.support) : v ∈ R := by
    have hbv := hbz.trans (reachable_on_cycle_after_bridge hq hb hz hv)
    exact (right v).mpr fun hmem =>
      SimpleGraph.isBridge_iff.mp hb (((left v).mp hmem).trans hbv.symm)
  have hzL := (right z).mp (hR z hz)
  have haR : a ∉ R := fun he => (right a).mp he hl
  have hcardL := h.card_induce_of_contains_cycle hp hq hne L hcL hL ⟨z, hz, hzL⟩
  have hcardR := h.card_induce_of_contains_cycle hq hp hne.symm R hcR hR ⟨a, ha, haR⟩
  have hacy := h.acyclic_induce_of_misses_cycles hp hq hne (L.erase a)
    ⟨a, ha, notMem_erase _ _⟩ ⟨z, hz, fun he => hzL (mem_of_mem_erase he)⟩
  refine ⟨L, R, a, b, ?_, hb, ha, hL, hR⟩
  exact ⟨Finset.disjoint_left.mpr (fun i hi hj => (right i).mp hj hi),
    union_sdiff_of_subset (subset_univ _),
    hl, hr, hab, cross, hcL, hcR, hcardL, hcardR, hacy⟩

end PositiveSquareEnergy.ExactlyTwoCycles
