module
public import OrdinalGraphEmbeddings.HostRamsey
public import OrdinalGraphEmbeddings.GeometryCorollaries
public import OrdinalGraphEmbeddings.OneCoordinateHost
import all OrdinalGraphEmbeddings.HostRamsey

/-! # The entire class threshold at all positive host dimensions
The one-coordinate exception uses a genuine finite edge-containing guest
at every guest universe, not an unavailable countable product in universe zero. -/
public section
open scoped Ordinal
universe u v w
namespace OrdinalGraphEmbeddings

/-- No actual one-coordinate host forces any edge-containing graph in a
nonempty palette, irrespective of the allowed number of colours. -/
theorem ordinalForces_one_impossible {V : Type u} {G : SimpleGraph V} {Q : Type w}
    [Nonempty Q] {d : ℕ} {x y : V} (hxy : G.Adj x y) :
    ¬ OrdinalForces.{u,v,w} G 1 Q d := by
  classical
  rintro ⟨W,H,β,⟨g⟩,h⟩
  obtain ⟨f,_⟩ := h (fun _ ↦ Classical.choice inferInstance)
  exact ordinalProduct_one_not_adj _ _ (g.val.map_adj (f.val.map_adj hxy))

/-- An edge-containing two-vertex guest in every vertex universe belongs
to every full-cut class of dimension at least two. -/
theorem fullCutClass_has_edge_guest (r : ℕ) (hr : 2≤r) :
    ∃ (V : Type u) (G : SimpleGraph V), InCutClass G (fullCoordinateCuts r) ∧
      ∃ x y, G.Adj x y := by
  classical
  let V := ULift.{u} Bool
  let G : SimpleGraph V := ⊤
  obtain ⟨f⟩ := (finiteGraph_embeds_Two G :
    Nonempty (WeakEmbedding G (ordinalProductGraph 2 ((Fintype.card V:ℕ):Ordinal.{0}))))
  have hpos : 0<((Fintype.card V:ℕ):Ordinal.{0}) := by
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card V)
  let g := ordinalPaddingHom hr hpos
  refine ⟨V,G,inFullCutClass_of_ordinalProductHom hr (g.comp f.val),⟨⟨false⟩,⟨true⟩,?_⟩⟩
  change (⊤ : SimpleGraph V).Adj (ULift.up false) (ULift.up true)
  intro h; exact Bool.false_ne_true (congrArg ULift.down h)

/-- Section 4's whole-class threshold without excluding n=0. -/
theorem ordinalClassHost_threshold_allPositive (k q n : ℕ) (hk : 0<k) (hq : 0<q) :
    (∀ (V : Type u) (G : SimpleGraph V), InCutClass G (fullCoordinateCuts (k+1)) →
      OrdinalForces.{u,u+1,0} G (n+1) (Fin q) 1) ↔
      1+finiteUnionsNumber k q hk hq ≤ n+1 := by
  constructor
  · intro h
    by_cases hs : 2≤n+1
    · exact (ordinalClassHost_threshold k q n hk hq hs).mp h
    · have hn : n=0 := by omega
      subst n
      let _ : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
      obtain ⟨V,G,hG,x,y,hxy⟩ := fullCutClass_has_edge_guest.{u} (k+1) (by omega)
      exact (ordinalForces_one_impossible hxy (h V G hG)).elim
  · intro h V G hG
    exact ordinalMonochromaticHost_dimension_upper hk hq (by omega) hG

theorem ordinalClassHost_threshold_positive (k q s : ℕ) (hk : 0<k) (hq : 0<q) (hs : 0<s) :
    (∀ (V : Type u) (G : SimpleGraph V), InCutClass G (fullCoordinateCuts (k+1)) →
      OrdinalForces.{u,u+1,0} G s (Fin q) 1) ↔
      1+finiteUnionsNumber k q hk hq≤s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  exact ordinalClassHost_threshold_allPositive k q n hk hq

/-- Countably infinite palette fails in the union of all positive
ordinal-product dimensions, including the edgeless one-coordinate class. -/
theorem ordinal_union_countablePalette_failure_positive {s : ℕ} (hs : 1≤s) :
    ¬ OrdinalForces.{1,v,0} (ordinalProductGraph 3 (Ordinal.omega0 : Ordinal.{0})) s ℕ 1 := by
  by_cases hh : 2≤s
  · exact ordinal_union_countablePalette_failure hh
  · have he : s=1 := by omega
    subst s
    obtain ⟨x,y,hxy⟩ := ordinalProduct_hasEdge (by decide : 2≤3)
      (le_rfl : Ordinal.omega0≤(Ordinal.omega0 : Ordinal.{0}))
    exact ordinalForces_one_impossible hxy

end OrdinalGraphEmbeddings
