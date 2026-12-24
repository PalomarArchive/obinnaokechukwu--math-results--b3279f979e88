module
public import OrdinalGraphEmbeddings.HostThreshold
public import OrdinalGraphEmbeddings.PaletteRamsey
public import OrdinalGraphEmbeddings.CutSufficiency
import all OrdinalGraphEmbeddings.CutNecessity
import all OrdinalGraphEmbeddings.CutSufficiency
import all OrdinalGraphEmbeddings.PaletteRamsey

/-! # Graph-host thresholds and Galvin–Ramsey consequences -/

public section
open scoped Ordinal
universe u v w
namespace OrdinalGraphEmbeddings

/-- A host is an arbitrary weak subgraph of an ordinal product, rather than
a product itself. The host precedes the universal edge colouring. -/
def OrdinalForces {V : Type u} (G : SimpleGraph V) (s : ℕ) (Q : Type w) (d : ℕ) : Prop :=
  ∃ (W : Type v) (H : SimpleGraph W) (β : Ordinal.{v}),
    Nonempty (WeakEmbedding H (ordinalProductGraph s β)) ∧
    ∀ color : EdgeColoring H Q, ∃ e : WeakEmbedding G H, WeakCopyUsesAtMost color e d

theorem ordinalForces_iff_cutForces {V : Type u} (G : SimpleGraph V) {s : ℕ}
    (hs : 2 ≤ s) (Q : Type w) (d : ℕ) :
    OrdinalForces.{u,v,w} G s Q d ↔ CutForces.{u,v,w} G (fullCoordinateCuts s) Q d := by
  constructor
  · rintro ⟨W,H,β,⟨f⟩,h⟩
    exact ⟨W,H,inFullCutClass_of_ordinalProductHom hs f.val,h⟩
  · rintro ⟨W,H,hH,h⟩
    obtain ⟨β,f⟩ := exists_ordinalProductWeakEmbedding_of_inFullCutClass hs hH
    exact ⟨W,H,β,f,h⟩

/-- Forcing the whole countable ordinal product forces its separated subgraph,
so the finite full-cut table is necessary. -/
theorem table_of_ordinalOmegaForces {r s d : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {Q : Type w}
    (h : OrdinalForces.{1,v,w} (ordinalProductGraph r (Ordinal.omega0 : Ordinal.{0})) s Q d) :
    CutTableCondition (fullCoordinateCuts r) (fullCoordinateCuts s) Q d := by
  obtain ⟨W,H,hH,hForces⟩ := (ordinalForces_iff_cutForces _ hs Q d).mp h
  have hpos : 1 ≤ r := by omega
  let U := separatedCutGraph (X := ℕ) hpos (fullCoordinateCuts r)
  let T := ordinalProductGraph r (Ordinal.omega0 : Ordinal.{0})
  let incl : WeakEmbedding U T := separatedCutNat_weakEmbedding_product hpos le_rfl (fullCoordinateCuts r)
  apply cutTableCondition_of_singleGuest hpos H hH
  intro color
  obtain ⟨f,palette,hsize,hpalette⟩ := hForces color
  let copy : WeakEmbedding U H := ⟨f.val.comp incl.val, f.property.comp incl.property⟩
  refine ⟨copy,palette,hsize,?_⟩
  intro e
  have edgeEq : weakCopyEdge copy e = weakCopyEdge f (weakCopyEdge incl e) := by
    apply Subtype.ext
    exact (Sym2.map_map (g := f.val) (f := incl.val) e.val).symm
  rw [edgeEq]
  exact hpalette (weakCopyEdge incl e)

/-- The minimum self-map of a full cut family cannot identify distinct cuts. -/
theorem fullCut_selfMinimum {r : ℕ} (hr : 2 ≤ r) :
    selfCutMinimum (fullCoordinateCuts r) = (fullCoordinateCuts r).card := by
  classical
  obtain ⟨φ,hφ,hmin⟩ := selfCutMinimum_exists (fullCoordinateCuts r)
  have honto := (fullCut_admissible_iff_surjective hr φ).mp hφ
  have hinj := cutPullbackMap_injective_of_surjective hφ honto
  have hcard : Fintype.card {D // D ∈ fullCoordinateCuts r} = (fullCoordinateCuts r).card :=
    Fintype.card_coe _
  rw [← hmin]
  unfold selfCutImage
  rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,hcard]

theorem fullCut_card_gt_one {r : ℕ} (hr : 3 ≤ r) : 1 < (fullCoordinateCuts r).card := by
  obtain ⟨n,rfl⟩ : ∃ n, r = n+1 := ⟨r-1,by omega⟩
  rw [fullCoordinateCuts_card]
  have hp : 2^2 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- A fixed dimension ≥3 fails already for two colours on the countable product. -/
theorem ordinal_fixedDimension_twoColor_failure {r : ℕ} (hr : 3 ≤ r) :
    ¬ OrdinalForces.{1,v,0} (ordinalProductGraph r (Ordinal.omega0 : Ordinal.{0})) r (Fin 2) 1 := by
  intro h
  have ht := table_of_ordinalOmegaForces (by omega : 2 ≤ r) (by omega) h
  have hm := (selfCutTableCondition_iff (fullCoordinateCuts r) (by decide : 0 < 2)).mp ht
  rw [fullCut_selfMinimum (by omega)] at hm
  have hc := fullCut_card_gt_one hr
  omega

/-- No finite-dimensional host can force the three-dimensional countable graph
in a countably infinite palette, even if the host ordinal is arbitrary. -/
theorem ordinal_union_countablePalette_failure {s : ℕ} (hs : 2 ≤ s) :
    ¬ OrdinalForces.{1,v,0} (ordinalProductGraph 3 (Ordinal.omega0 : Ordinal.{0})) s ℕ 1 := by
  classical
  intro h
  have ht := table_of_ordinalOmegaForces (r := 3) (by decide) hs h
  let e : {D // D ∈ fullCoordinateCuts s} ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  have hrs : 3 ≤ s := by
    obtain ⟨φ,hφ,_,_,_⟩ := ht e
    have honto := (fullCut_admissible_iff_surjective (by decide : 2 ≤ 3) φ).mp hφ
    simpa using Fintype.card_le_of_surjective φ honto
  have hh := (fullCutTableCondition_injectivePalette (by decide : 2 ≤ 3) hrs e).mp ht
  exact (not_le_of_gt (fullCut_card_gt_one (by decide : 3 ≤ 3))) hh

/-- The full threshold for arbitrary represented guests: the finite-unions
number suffices for a genuine ordinal-product host. -/
theorem ordinalMonochromaticHost_dimension_upper {k q n : ℕ} (hk : 0 < k) (hq : 0 < q)
    (hN : finiteUnionsNumber k q hk hq ≤ n)
    {V : Type u} {G : SimpleGraph V}
    (hG : InCutClass G (fullCoordinateCuts (k+1))) :
    OrdinalForces.{u,u+1,0} G (n+1) (Fin q) 1 := by
  let _ : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  have hT := (fullCutTableCondition_iff_finiteUnionsNumber_le k q n hk hq).mpr hN
  have hn : 2 ≤ n+1 := by
    classical
    obtain ⟨φ,hφ,_,_,_⟩ := hT (fun _ => ⟨0,hq⟩)
    have honto := (fullCut_admissible_iff_surjective (by omega : 2 ≤ k+1) φ).mp hφ
    have h := Fintype.card_le_of_surjective φ honto
    simp only [Fintype.card_fin] at h
    omega
  exact (ordinalForces_iff_cutForces G hn _ _).mpr
    (cutForces_of_cutTableCondition (by omega) hG hT)

/-- The exact dimension threshold for the countable product itself, with no
assumptions on a host besides weak embedding in an ordinal product. -/
theorem ordinalOmegaHost_threshold (k q n : ℕ) (hk : 0 < k) (hq : 0 < q) :
    OrdinalForces.{1,2,0} (ordinalProductGraph (k+1) (Ordinal.omega0 : Ordinal.{0}))
      (n+1) (Fin q) 1 ↔ 1 + finiteUnionsNumber k q hk hq ≤ n+1 := by
  constructor
  · rintro ⟨W,H,β,⟨f⟩,h⟩
    exact ordinalMonochromaticHost_dimension_lower k q n hk hq H f h
  · intro h
    have hG := inFullCutClass_of_ordinalProductHom (by omega : 2 ≤ k+1)
      (show ordinalProductGraph (k+1) (Ordinal.omega0 : Ordinal.{0}) →g
        ordinalProductGraph (k+1) (Ordinal.omega0 : Ordinal.{0}) from ⟨id,fun h => h⟩)
    exact ordinalMonochromaticHost_dimension_upper hk hq (by omega) hG

/-- Exact first two-colour host example, including both attainability and necessity. -/
theorem ordinalOmegaThree_twoColorHost_threshold (n : ℕ) :
    OrdinalForces.{1,2,0} (ordinalProductGraph 3 (Ordinal.omega0 : Ordinal.{0}))
      (n+1) (Fin 2) 1 ↔ 6 ≤ n+1 := by
  rw [ordinalOmegaHost_threshold 2 2 n (by decide) (by decide),finiteUnionsNumber_two_two]

/-- Unrestricted Galvin–Ramsey property for the strict two-coordinate class. -/
theorem ordinal_two_unrestricted {V : Type u} {G : SimpleGraph V}
    (hG : InCutClass G (fullCoordinateCuts 2)) (Q : Type w) [Nonempty Q] :
    OrdinalForces.{u,(max u w)+1,w} G 2 Q 1 :=
  (ordinalForces_iff_cutForces G (by decide) Q 1).mpr
    (cutForces_of_cutTableCondition (by decide) hG (fullCutTwo_table Q))

/-- For every finite positive palette, every represented graph in the union
of finite-dimensional strict-product classes is forced in that union. -/
theorem ordinal_union_finitePalette {r q : ℕ} (hr : 2 ≤ r) (hq : 0 < q)
    {V : Type u} {G : SimpleGraph V} (hG : InCutClass G (fullCoordinateCuts r)) :
    ∃ s : ℕ, 2 ≤ s ∧ OrdinalForces.{u,u+1,0} G s (Fin q) 1 := by
  let k := r-1
  have hk : 0 < k := by omega
  let n := finiteUnionsNumber k q hk hq
  have hr' : k+1 = r := by omega
  have hh := ordinalMonochromaticHost_dimension_upper hk hq
    (n := n) le_rfl (show InCutClass G (fullCoordinateCuts (k+1)) from hr'.symm ▸ hG)
  have hs : 2 ≤ n+1 := by
    -- This must follow from the finite-unions property, even for edgeless G.
    have hT := (fullCutTableCondition_iff_finiteUnionsNumber_le k q n hk hq).mpr le_rfl
    obtain ⟨φ,hφ,_,_,_⟩ := hT (fun _ => ⟨0,hq⟩)
    have honto := (fullCut_admissible_iff_surjective (by omega : 2 ≤ k+1) φ).mp hφ
    have h := Fintype.card_le_of_surjective φ honto
    simp only [Fintype.card_fin] at h
    omega
  exact ⟨n+1,hs,hh⟩

/-- The same threshold for the entire represented class, at any guest universe. -/
theorem ordinalClassHost_threshold (k q n : ℕ) (hk : 0 < k) (hq : 0 < q)
    (hs : 2 ≤ n+1) :
    (∀ (V : Type u) (G : SimpleGraph V), InCutClass G (fullCoordinateCuts (k+1)) →
      OrdinalForces.{u,u+1,0} G (n+1) (Fin q) 1) ↔
      1 + finiteUnionsNumber k q hk hq ≤ n+1 := by
  let _ : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  constructor
  · intro h
    have hc : CutClassForces.{u,u+1,0} (fullCoordinateCuts (k+1))
        (fullCoordinateCuts (n+1)) (Fin q) 1 :=
      fun V G hG => (ordinalForces_iff_cutForces G hs _ _).mp (h V G hG)
    have ht := (cutTableCondition_iff_cutClassForces.{u,0} (by omega : 1 ≤ k+1)
      (by omega : 1 ≤ n+1)).mpr hc
    have hn := (fullCutTableCondition_iff_finiteUnionsNumber_le k q n hk hq).mp ht
    omega
  · intro h V G hG
    exact ordinalMonochromaticHost_dimension_upper hk hq (by omega) hG

private theorem positive_of_family {r : ℕ} {A : CutFamily r} (hA : A.Nonempty) : 1 ≤ r := by
  obtain ⟨D,_⟩ := hA
  obtain ⟨P,hP,_,_⟩ := D.property
  obtain ⟨i,_⟩ := hP
  have := i.isLt
  omega

/-- The fixed-family exact palette theorem at the genuine graph-forcing level:
every graph in the family is forced by a host in that family with d colours. -/
theorem selfCutClassForces_finitePalette {r d : ℕ} {A : CutFamily r} (hA : A.Nonempty)
    (Q : Type w) [Fintype Q] [Nonempty Q] :
    CutClassForces.{u,(max u w)+1,w} A A Q d ↔
      min (Fintype.card Q) (selfCutMinimum A) ≤ d :=
  ((cutTableCondition_iff_cutClassForces.{u,w} (positive_of_family hA)
    (positive_of_family hA)).symm).trans (selfCutTableCondition_finitePalette A Q)

theorem selfCutClassForces_infinitePalette {r d : ℕ} {A : CutFamily r} (hA : A.Nonempty)
    (Q : Type w) [Infinite Q] :
    CutClassForces.{u,(max u w)+1,w} A A Q d ↔ selfCutMinimum A ≤ d :=
  ((cutTableCondition_iff_cutClassForces.{u,w} (positive_of_family hA)
    (positive_of_family hA)).symm).trans (selfCutTableCondition_infinitePalette A Q)

/-- A nonempty fixed family has the two-colour property exactly when all cuts
separate a common pair of coordinates. -/
theorem selfCutClassForces_twoColor_iff {r : ℕ} {A : CutFamily r} (hA : A.Nonempty) :
    CutClassForces.{u,u+1,0} A A (Fin 2) 1 ↔
      ∃ i j : Fin r, AlwaysSeparated A i j := by
  rw [selfCutClassForces_finitePalette hA,Fintype.card_fin,←selfCutMinimum_eq_one_iff hA]
  obtain ⟨D,hD⟩ := hA
  obtain ⟨φ,hφ,hmin⟩ := selfCutMinimum_exists A
  have hnonempty : (selfCutImage A φ hφ).Nonempty :=
    ⟨_,Finset.mem_image.mpr ⟨⟨D,hD⟩,Finset.mem_univ _,rfl⟩⟩
  have hp := Finset.card_pos.mpr hnonempty
  omega

/-- If all host cuts can have distinct colours, the exact number of colours
guaranteed to remain on the countable full guest is its number of cuts. -/
theorem ordinalOmegaForces_largePalette {r s d : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    {Q : Type w} [Nonempty Q] (e : {D // D ∈ fullCoordinateCuts s} ↪ Q) :
    OrdinalForces.{1,(max 1 w)+1,w} (ordinalProductGraph r (Ordinal.omega0 : Ordinal.{0}))
        s Q d ↔ (fullCoordinateCuts r).card ≤ d := by
  have hs : 2 ≤ s := hr.trans hrs
  constructor
  · intro h
    exact (fullCutTableCondition_injectivePalette hr hrs e).mp (table_of_ordinalOmegaForces hr hs h)
  · intro h
    have hG := inFullCutClass_of_ordinalProductHom hr
      (show ordinalProductGraph r (Ordinal.omega0 : Ordinal.{0}) →g
        ordinalProductGraph r (Ordinal.omega0 : Ordinal.{0}) from ⟨id,fun h => h⟩)
    exact (ordinalForces_iff_cutForces _ hs Q d).mpr
      (cutForces_of_cutTableCondition (by omega) hG ((fullCutTableCondition_injectivePalette hr hrs e).mpr h))

/-- Finite palettes in arbitrary colour universes also have the union property. -/
theorem ordinal_union_arbitraryFinitePalette {r : ℕ} (hr : 2 ≤ r)
    {V : Type u} {G : SimpleGraph V} (hG : InCutClass G (fullCoordinateCuts r))
    (Q : Type w) [Fintype Q] [Nonempty Q] :
    ∃ s : ℕ, 2 ≤ s ∧ OrdinalForces.{u,(max u w)+1,w} G s Q 1 := by
  let k := r-1
  let q := Fintype.card Q
  have hk : 0 < k := by omega
  have hq : 0 < q := Fintype.card_pos
  let n := finiteUnionsNumber k q hk hq
  have hr' : k+1 = r := by omega
  have hT := (fullCutTableCondition_iff_finiteUnionsNumber_le k q n hk hq).mpr le_rfl
  have hs : 2 ≤ n+1 := by
    obtain ⟨φ,hφ,_,_,_⟩ := hT (fun _ => ⟨0,hq⟩)
    have honto := (fullCut_admissible_iff_surjective (by omega : 2 ≤ k+1) φ).mp hφ
    have h := Fintype.card_le_of_surjective φ honto
    simp only [Fintype.card_fin] at h
    omega
  have htQ := (cutTableCondition_equivPalette (fullCoordinateCuts (k+1))
    (fullCoordinateCuts (n+1)) (Fintype.equivFin Q)).mpr hT
  rw [hr'] at htQ
  exact ⟨n+1,hs,(ordinalForces_iff_cutForces G hs Q 1).mpr
    (cutForces_of_cutTableCondition (by omega) hG htQ)⟩

end OrdinalGraphEmbeddings
