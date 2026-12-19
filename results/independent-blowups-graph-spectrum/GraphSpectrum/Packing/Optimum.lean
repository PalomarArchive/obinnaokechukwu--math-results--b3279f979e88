module

public import GraphSpectrum.Codes
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! # Fractional packings: existence and the linear laws (§2)

Maximize on the actual set of feasible vertex weights. No linear
programming duality or rationality assumption is needed.
-/

noncomputable section
open Finset
open scoped Classical
namespace GraphSpectrum
variable {G H : Graph} {w : G.V → ℝ}

theorem Graph.Feasible.zero (G : Graph) : G.Feasible (fun _ => 0) :=
  ⟨fun _ => le_rfl, fun A _ => by simp⟩

theorem Graph.Feasible.le_one (hw : G.Feasible w) (x : G.V) : w x ≤ 1 := by
  simpa using hw.clique {x} (by simp)

theorem Graph.compact_feasible (G : Graph) : IsCompact {w | G.Feasible w} := by
  have hbox : IsCompact (Set.Icc (0 : G.V → ℝ) 1) := isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have eq : {w | G.Feasible w} = {w : G.V → ℝ |
        (∀ x, 0 ≤ w x) ∧ ∀ A : Finset G.V, G.graph.IsClique A → ∑ x ∈ A, w x ≤ 1} := by
      ext w
      exact ⟨fun h => ⟨h.nonneg, h.clique⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [eq]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun x =>
      isClosed_le continuous_const (continuous_apply x)) ?_
    exact isClosed_iInter fun A => isClosed_iInter fun _ =>
      isClosed_le (continuous_finsetSum A fun x _ => continuous_apply x) continuous_const
  · intro w hw
    exact ⟨hw.nonneg, hw.le_one⟩

theorem packing_attained (G : Graph) :
    IsGreatest (G.mass '' {w | G.Feasible w}) G.kappa := by
  have cont : Continuous G.mass := continuous_finsetSum _ (fun i _ => continuous_apply i)
  exact (G.compact_feasible.image cont).isGreatest_sSup
    ⟨_, _, Graph.Feasible.zero G, rfl⟩

theorem Graph.Feasible.mass_le (hw : G.Feasible w) : G.mass w ≤ G.kappa :=
  (packing_attained G).2 ⟨w, hw, rfl⟩

theorem Graph.optimal (G : Graph) : ∃ w, G.Feasible w ∧ G.mass w = G.kappa :=
  (packing_attained G).1

theorem localMass_pos {F : Graph} {w : F.V → ℝ} (hw : F.Feasible w) (hp : 0 < F.mass w) :
    0 < F.localMass w := by
  obtain ⟨a, ha⟩ : ∃ a, 0 < w a := by
    by_contra! h
    exact hp.not_ge (sum_nonpos fun x _ => h x)
  have hmem : a ∈ F.closed a := mem_filter.mpr ⟨mem_univ _, .inl rfl⟩
  exact ha.trans_le ((single_le_sum (f := w) (fun x _ => hw.nonneg x) hmem).trans
    (le_csSup (Set.finite_range _).bddAbove ⟨a, rfl⟩))

/-- A clique pulls back to a clique, even when distinct vertices coincide
under the comparison map. -/
theorem packing_mono (h : G ≼ H) : G.kappa ≤ H.kappa := by
  obtain ⟨w, hw, hmass⟩ := G.optimal
  obtain ⟨φ, hφ⟩ := h
  let b := fun y => ∑ x with φ x = y, w x
  have hb : H.Feasible b := by
    refine ⟨fun _ => sum_nonneg fun _ _ => hw.nonneg _, ?_⟩
    intro C hC
    let A := univ.filter (fun x => φ x ∈ C)
    have hA : G.graph.IsClique A := by
      intro x hx y hy ne
      apply Or.resolve_left (hφ x y _) ne
      by_cases he : φ x = φ y
      · exact .inl he
      · exact .inr (hC (mem_filter.mp hx).2 (mem_filter.mp hy).2 he)
    have hmap (x) (hx : x ∈ A) : φ x ∈ C := (mem_filter.mp hx).2
    apply le_trans _ (hw.clique A hA)
    rw [← sum_fiberwise_of_maps_to hmap w]
    refine le_of_eq (sum_congr rfl fun y hy => ?_)
    unfold b
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [A, mem_filter, mem_univ, true_and]
    exact ⟨fun e => ⟨e.symm ▸ hy, e⟩, And.right⟩
  rw [← hmass, Graph.mass, ← sum_fiberwise univ φ w] -- expand the mass
  exact hb.mass_le

private theorem restrict_packing (hw : G.Feasible w) (i : H.V → G.V)
    (hi : Function.Injective i) (hc : ∀ x y, H.conf x y → G.conf (i x) (i y)) :
    H.Feasible (fun x => w (i x)) := by
  refine ⟨fun _ => hw.nonneg _, ?_⟩
  intro A hA
  rw [← sum_image (f := w) hi.injOn]
  apply hw.clique
  intro x hx y hy ne
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  exact (hc a b (.inr (hA ha hb (mt (congrArg i) ne)))).resolve_left ne

private theorem sum_packing {v : H.V → ℝ} (hw : G.Feasible w) (hv : H.Feasible v) :
    (G.add H).Feasible (Sum.elim w v) := by
  refine ⟨?_, ?_⟩
  · rintro (x|y)
    · exact hw.nonneg x
    · exact hv.nonneg y
  intro A hA
  change Finset (G.V ⊕ H.V) at A
  have hl : G.graph.IsClique A.toLeft := by
    intro x hx y hy ne
    exact ((Graph.conf_add_ll (G := G) (H := H) x y).mp
      (.inr (hA (mem_toLeft.mp hx) (mem_toLeft.mp hy) (fun e => ne (Sum.inl.inj e))))).resolve_left ne
  have hr : H.graph.IsClique A.toRight := by
    intro x hx y hy ne
    exact ((Graph.conf_add_rr (G := G) (H := H) x y).mp
      (.inr (hA (mem_toRight.mp hx) (mem_toRight.mp hy) (fun e => ne (Sum.inr.inj e))))).resolve_left ne
  erw [sum_sum_eq_sum_toLeft_add_sum_toRight A (Sum.elim w v)]
  by_cases he : A.toLeft = ∅
  · simpa [he] using hv.clique _ hr
  have he' : A.toRight = ∅ := by
    by_contra he'
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr he'
    exact Graph.not_conf_add_lr (G := G) (H := H) x y
      (.inr (hA (mem_toLeft.mp hx) (mem_toRight.mp hy) (by
        change (Sum.inl x : G.V ⊕ H.V) ≠ Sum.inr y
        simp)))
  simpa [he'] using hw.clique _ hl

theorem packing_add (G H : Graph) : (G.add H).kappa = G.kappa + H.kappa := by
  apply le_antisymm
  · obtain ⟨b, hb, e⟩ := (G.add H).optimal
    have hl := restrict_packing (H := G) hb Sum.inl Sum.inl_injective
      (fun x y => (Graph.conf_add_ll x y).mpr)
    have hr := restrict_packing (H := H) hb Sum.inr Sum.inr_injective
      (fun x y => (Graph.conf_add_rr x y).mpr)
    rw [← e]
    exact (Fintype.sum_sum_type b).trans_le (add_le_add hl.mass_le hr.mass_le)
  · obtain ⟨w, hw, ew⟩ := G.optimal
    obtain ⟨v, hv, ev⟩ := H.optimal
    rw [← ew, ← ev]
    exact (Fintype.sum_sum_type (Sum.elim w v)).symm.trans_le (sum_packing hw hv).mass_le

theorem packing_state : IsState Graph.kappa := by
  refine ⟨?_, ?_, packing_add, fun {_ _} h => packing_mono h⟩
  · intro X
    simpa [Graph.mass] using (Graph.Feasible.zero X).mass_le
  · let U := Graph.edgeless 1
    have hm (w : U.V → ℝ) : U.mass w = w (0 : Fin 1) := by
      change (∑ i : Fin 1, w i) = _
      simp; exact sum_singleton _ _
    apply le_antisymm
    · obtain ⟨w, hw, e⟩ := U.optimal
      rw [← e, hm]
      exact hw.le_one _
    · have hu : U.Feasible (fun _ => 1) := by
        refine ⟨fun x => zero_le_one, ?_⟩
        intro A _
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => zero_le_one)).trans_eq
          (hm (fun _ => 1))
      exact (hm (fun _ => 1)).symm.trans_le hu.mass_le
end GraphSpectrum
