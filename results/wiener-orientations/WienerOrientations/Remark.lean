module

public import WienerOrientations.Host
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

/-! Directed paths in every minimizer and color descent (§5, Remark 5.2). -/
namespace WienerOrientations
set_option autoImplicit false

/-- A simple directed path of exactly `m` arcs, with all `m+1` vertices distinct. -/
def hasPath {V : Type*} (D : Digraph V) (m : ℕ) : Prop :=
  ∃ f : Fin (m+1) ↪ V, ∀ i : Fin m, D.Adj (f i.castSucc) (f i.succ)

namespace Remark

private def clock (m : ℕ) : Digraph (Fin (2*m + 4)) :=
  ⟨fun x y => y = x + 1⟩

private theorem step (m : ℕ) (x y : Fin (2*m+4)) :
    (clock m).Adj x y ↔
    (y.val = x.val + 1 ∨ (x.val + 1 = 2*m + 4 ∧ y.val = 0)) := by
  change y = x + 1 ↔ _
  rw [Fin.ext_iff, Fin.val_add_one]
  split
  · next h => rw [Fin.ext_iff, Fin.val_last] at h; omega
  · next hn => rw [Fin.ext_iff, Fin.val_last] at hn; omega

private theorem orient (m : ℕ) :
    Orients (SimpleGraph.cycleGraph (2*m+4)) (clock m) := by
  constructor
  · intro x y
    rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
    exact or_comm
  · intro x y h₁ h₂
    rw [step] at h₁ h₂
    omega

private theorem has_edge (m : ℕ) :
    ∃ x y, (SimpleGraph.cycleGraph (2*m+4)).Adj x y := by
  exact ⟨0,0+1, ((orient m).support _ _).mpr (.inl rfl)⟩

private theorem bipartite (m : ℕ) :
    (SimpleGraph.cycleGraph (2*m+4)).Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨x.val % 2,by omega⟩) ?_⟩
  intro x y h heq
  rw [(orient m).support x y, step, step] at h
  change (⟨x.val % 2,_⟩ : Fin 2) = ⟨y.val % 2,_⟩ at heq
  simp only [Fin.ext_iff] at heq
  omega

private theorem reverse_path {V : Type*} {D : Digraph V} {m : ℕ}
    (h : hasPath D m) : hasPath (reverse D) m := by
  obtain ⟨f,hf⟩ := h
  refine ⟨⟨fun i => f i.rev,fun i j he => Fin.rev_injective (f.injective he)⟩,?_⟩
  intro i
  change D.Adj (f i.succ.rev) (f i.castSucc.rev)
  rw [Fin.rev_succ, Fin.rev_castSucc]
  exact hf i.rev

end Remark

theorem long_paths (m k : ℕ) (hk : 0 < k) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      G.Colorable 3 ∧ vertexConnected G k ∧ G.diam = 2 ∧
      ∀ D : Digraph W, Orients G D → wiener D = minimum G → hasPath D m := by
  obtain ⟨W,inst,G,e,D,hk',hd,hχ,_,_,_,ha,_,hm,_⟩ :=
    forcing _ _ (Remark.orient m) (Remark.has_edge m) 1 k (by decide) hk
  have hc : G.Colorable 3 := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable,hχ]
    have ht := SimpleGraph.chromaticNumber_le_iff_colorable.mpr (Remark.bipartite m)
    exact (add_le_add_left ht 1).trans (by norm_num)
  have hp : hasPath D m := by
    let b : Fin (m+1) ↪ Fin (2*m+4) := Fin.castLEEmb (by omega)
    refine ⟨b.trans e.toEmbedding,?_⟩
    intro i
    apply (ha _ _).mpr
    rw [Remark.step]
    left
    rfl
  refine ⟨W,inst,G,hc,hk',hd,?_⟩
  intro A hA hmin
  rcases (hm A hA).mp hmin with rfl|rfl
  · exact hp
  · exact Remark.reverse_path hp

theorem color_descent {V : Type*} (G : SimpleGraph V) (q : ℕ)
    (c : G.Coloring (Fin q)) :
    ∃ D : Digraph V, Orients G D ∧ (∀ x y, D.Adj x y ↔ G.Adj x y ∧ c y < c x) ∧
      acyclic D ∧ ∀ x y n, reachesIn D x y n → n < q := by
  let D : Digraph V := ⟨fun x y => G.Adj x y ∧ c y < c x⟩
  have hd : Orients G D := by
    constructor
    · intro x y
      constructor
      · intro h
        rcases lt_or_gt_of_ne (c.valid h) with hlt | hgt
        · exact .inr ⟨h.symm, hlt⟩
        · exact .inl ⟨h,hgt⟩
      · exact fun h => h.elim (fun a => a.1) (fun a => a.1.symm)
    · exact fun h h' => lt_asymm h.2 h'.2
  have bound (x y : V) (n : ℕ) (h : reachesIn D x y n) :
      (c y).val + n ≤ (c x).val := by
    induction n generalizing x with
    | zero =>
      change x = y at h
      simp [h]
    | succ n ih =>
      obtain ⟨z,hz,hzy⟩ := h
      have ha : (c z).val < (c x).val := hz.2
      have := ih z hzy
      omega
  refine ⟨D,hd,fun _ _ => Iff.rfl,?_,?_⟩
  · intro x n h
    have := bound x x (n+1) h
    omega
  · intro x y n h
    have := bound x y n h
    omega

theorem acyclic_of_colorable {V : Type*} {G : SimpleGraph V} {q : ℕ}
    (h : G.Colorable q) : ∃ D : Digraph V, Orients G D ∧ acyclic D := by
  obtain ⟨D,hD,_,ha,_⟩ := color_descent G q h.some
  exact ⟨D,hD,ha⟩

end WienerOrientations
