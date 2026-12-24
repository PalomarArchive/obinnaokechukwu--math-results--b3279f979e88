module
public import OrdinalGraphEmbeddings.FractionalCovering

/-! # The finite covering game

A hidden side S is met when a sampled coordinate belongs to S. The
guaranteed success is its literal finite minimum over sides; the
game value is the supremum over actual probability distributions. -/
@[expose] public section
open scoped BigOperators
namespace OrdinalGraphEmbeddings
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def CoordinateDistribution (p : V→ℝ) : Prop :=
  (∀ i,0≤p i) ∧ ∑ i,p i=1

def SideSuccess (p : V→ℝ) (S : Finset V) : ℝ := ∑ i∈S,p i

noncomputable def successValues (H : Finset (Finset V)) (p : V→ℝ) : Finset ℝ := by
  classical
  exact H.image (SideSuccess p)

noncomputable def worstSuccess (H : Finset (Finset V)) (hH : H.Nonempty) (p : V→ℝ) : ℝ :=
  (successValues H p).min' (Finset.image_nonempty.mpr hH)

noncomputable def coveringGameValue (H : Finset (Finset V)) (hH : H.Nonempty) : ℝ :=
  sSup {v | ∃ p : V→ℝ,CoordinateDistribution p ∧ worstSuccess H hH p=v}

omit [Fintype V] [DecidableEq V] in
theorem worstSuccess_attained (H : Finset (Finset V)) (hH : H.Nonempty) (p : V→ℝ) :
    ∃ S∈H,SideSuccess p S=worstSuccess H hH p := by
  classical
  have hm := Finset.min'_mem (successValues H p) (Finset.image_nonempty.mpr hH)
  exact Finset.mem_image.mp hm

omit [Fintype V] [DecidableEq V] in
theorem worstSuccess_le_side (H : Finset (Finset V)) (hH : H.Nonempty) (p : V→ℝ)
    {S : Finset V} (hS : S∈H) : worstSuccess H hH p≤SideSuccess p S := by
  classical
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨S,hS,rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem le_worstSuccess_iff (H : Finset (Finset V)) (hH : H.Nonempty) (p : V→ℝ) (v : ℝ) :
    v≤worstSuccess H hH p ↔ ∀ S∈H,v≤SideSuccess p S := by
  constructor
  · intro h S hS
    exact h.trans (worstSuccess_le_side H hH p hS)
  · intro h
    classical
    apply Finset.le_min'
    rintro x hx
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hx
    exact h S hS

omit [DecidableEq V] in
theorem worstSuccess_nonneg (H : Finset (Finset V)) (hH : H.Nonempty)
    {p : V→ℝ} (hp : CoordinateDistribution p) : 0≤worstSuccess H hH p := by
  apply (le_worstSuccess_iff H hH p 0).mpr
  intro S _
  exact Finset.sum_nonneg (fun i _=>hp.1 i)

omit [DecidableEq V] in
theorem worstSuccess_le_one (H : Finset (Finset V)) (hH : H.Nonempty)
    {p : V→ℝ} (hp : CoordinateDistribution p) : worstSuccess H hH p≤1 := by
  have hNE := hH
  obtain ⟨S,hS⟩ := hNE
  have h := worstSuccess_le_side H hH p hS
  exact h.trans (by
    unfold SideSuccess
    rw [←hp.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>hp.1 i))

omit [DecidableEq V] in
theorem tauStar_one_le_of_nonempty (H : Finset (Finset V)) (hH : H.Nonempty)
    (hSides : ∀ S∈H,S.Nonempty) : 1≤tauStar H := by
  obtain ⟨w,hw,_,ht⟩ := tauStar_attained H hSides
  obtain ⟨S,hS⟩ := hH
  rw [←ht]
  exact (hw.2 S hS).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>hw.1 i))

omit [DecidableEq V] in
/-- A positive worst-case guarantee corresponds to literal division of
the probability weights by that guarantee. -/
theorem guarantee_iff_scaled_cover (H : Finset (Finset V)) (hH : H.Nonempty)
    {p : V→ℝ} (hp : CoordinateDistribution p) {v : ℝ} (hv : 0<v) :
    v≤worstSuccess H hH p ↔ FractionalCover H (fun i=>p i/v) := by
  rw [le_worstSuccess_iff H hH p v]
  constructor
  · intro h
    refine ⟨fun i=>div_nonneg (hp.1 i) hv.le,?_⟩
    intro S hS
    rw [←Finset.sum_div]
    apply (le_div_iff₀ hv).mpr
    simpa [SideSuccess] using h S hS
  · intro h S hS
    have hh := h.2 S hS
    rw [←Finset.sum_div] at hh
    have ht := (le_div_iff₀ hv).mp hh
    simpa [SideSuccess] using ht

omit [DecidableEq V] in
theorem worstSuccess_le_inverse_tauStar (H : Finset (Finset V)) (hH : H.Nonempty)
    (hSides : ∀ S∈H,S.Nonempty) {p : V→ℝ} (hp : CoordinateDistribution p) :
    worstSuccess H hH p≤1/tauStar H := by
  have hρ : 0<tauStar H := lt_of_lt_of_le (by norm_num) (tauStar_one_le_of_nonempty H hH hSides)
  let v := worstSuccess H hH p
  have hn : 0≤v := worstSuccess_nonneg H hH hp
  rcases hn.eq_or_lt with h|h
  · change v≤1/tauStar H
    rw [←h]
    exact div_nonneg (by norm_num) hρ.le
  · have hc := (guarantee_iff_scaled_cover H hH hp h).mp (le_refl v)
    have hq := tauStar_le hc
    rw [←Finset.sum_div,hp.2] at hq
    apply (le_div_iff₀ hρ).mpr
    simpa [mul_comm] using (le_div_iff₀ h).mp hq

omit [DecidableEq V] in
theorem coveringGame_optimal_distribution (H : Finset (Finset V)) (hH : H.Nonempty)
    (hSides : ∀ S∈H,S.Nonempty) :
    ∃ p : V→ℝ,CoordinateDistribution p ∧ worstSuccess H hH p=1/tauStar H := by
  obtain ⟨w,hw,_,ht⟩ := tauStar_attained H hSides
  have hρ : 0<tauStar H := lt_of_lt_of_le (by norm_num) (tauStar_one_le_of_nonempty H hH hSides)
  let p (i : V) := w i/tauStar H
  have hp : CoordinateDistribution p := by
    refine ⟨fun i=>div_nonneg (hw.1 i) hρ.le,?_⟩
    unfold p;rw [←Finset.sum_div,ht,div_self hρ.ne']
  refine ⟨p,hp,le_antisymm (worstSuccess_le_inverse_tauStar H hH hSides hp) ?_⟩
  apply (le_worstSuccess_iff H hH p (1/tauStar H)).mpr
  intro S hS
  unfold p SideSuccess
  rw [←Finset.sum_div]
  exact div_le_div_of_nonneg_right (hw.2 S hS) hρ.le

omit [DecidableEq V] in
theorem coveringGameValue_eq_inverse_tauStar (H : Finset (Finset V)) (hH : H.Nonempty)
    (hSides : ∀ S∈H,S.Nonempty) : coveringGameValue H hH=1/tauStar H := by
  obtain ⟨p,hp,hopt⟩ := coveringGame_optimal_distribution H hH hSides
  let X : Set ℝ := {v | ∃ p : V→ℝ,CoordinateDistribution p ∧ worstSuccess H hH p=v}
  change sSup X=_
  have hmem : 1/tauStar H∈X := ⟨p,hp,hopt⟩
  have hbound : ∀ x∈X,x≤1/tauStar H := by
    rintro _ ⟨q,hq,rfl⟩
    exact worstSuccess_le_inverse_tauStar H hH hSides hq
  exact le_antisymm (csSup_le ⟨_,hmem⟩ hbound) (le_csSup ⟨_,hbound⟩ hmem)

/-- The dual incidence search set indexed by the sampled coordinate:
its points are the actual hidden sides containing that coordinate. -/
def coordinateSearchSet (H : Finset (Finset V)) (i : V) : Finset {S // S∈H} :=
  H.attach.filter (fun S=>i∈S.val)

omit [Fintype V] in
theorem coordinateSearchSet_mem (H : Finset (Finset V)) (i : V) (S : {S // S∈H}) :
    S∈coordinateSearchSet H i ↔ i∈S.val := by
  simp [coordinateSearchSet]

theorem sideSuccess_eq_search_probability (H : Finset (Finset V)) (p : V→ℝ)
    (S : {S // S∈H}) :
    SideSuccess p S.val=∑ i∈Finset.univ.filter (fun i=>S∈coordinateSearchSet H i),p i := by
  have h : Finset.univ.filter (fun i=>S∈coordinateSearchSet H i)=S.val := by
    ext i
    simp [coordinateSearchSet_mem]
  rw [h]
  rfl

end OrdinalGraphEmbeddings
