module

public import AdderBounds.Clique

@[expose] public section

/-! # Inverse Prüfer construction
A deterministic list readout distinguishes the trees built from different words. We need only the lower bound.
-/
noncomputable section
open Finset
namespace AdderBounds.Graph.Clique
variable {V : Type} [LinearOrder V]
inductive Reads : Finset (Label V) → List V → Prop
  | stop {F : Finset (Label V)} (h : F.card=1) : Reads F []
  | peel {F : Finset (Label V)} {x y : V} {e : Label V} {l : List V}
    (size : 1 < F.card) (leaf : deg F x=1) (least : ∀ z, deg F z=1 → x ≤ z)
    (mem : e ∈ F) (ends : Ends e x y) (tail : Reads (F.erase e) l) : Reads F (y::l)
open scoped Classical in
def trees [Fintype V] (S : Finset V) := univ.filter (Tree S)

private theorem one {F : Finset (Label V)} {e f : Label V} {x y z : V}
    (h : deg F x=1) (he : e ∈ F) (hf : f ∈ F)
    (hx : Ends e x y) (hx' : Ends f x z) : e=f ∧ y=z := by
  classical
  obtain ⟨w,hw⟩ := card_eq_one.mp h
  have eq : e=f := by
    have h₁ : e ∈ ({w} : Finset (Label V)) := by
      rw [←hw];exact mem_filter.mpr ⟨he,(hx.touch _).mpr (Or.inl rfl)⟩
    have h₂ : f ∈ ({w} : Finset (Label V)) := by
      rw [←hw];exact mem_filter.mpr ⟨hf,(hx'.touch _).mpr (Or.inl rfl)⟩
    exact (mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm
  subst f
  refine ⟨rfl,?_⟩
  rcases hx with a|a <;> rcases hx' with b|b <;>
    obtain ⟨c,d⟩ := Prod.mk.inj (a.symm.trans b) <;> solve | exact c | exact d | exact d.trans c | exact c.trans d

theorem unique {F : Finset (Label V)} {l l' : List V} (h : Reads F l) (h' : Reads F l') :
    l=l' := by
  induction h generalizing l' with
  | stop h =>
    cases h' with
    | stop => rfl
    | peel => omega
  | @peel F x y e l hs hl hm hf he _ ih =>
    cases h' with
    | stop => omega
    | @peel _ x' y' e' l' _ hl' hm' hf' he' ht =>
      have hx := le_antisymm (hm x' hl') (hm' x hl)
      subst x'
      obtain ⟨rfl,rfl⟩ := one hl hf hf' he he'
      rw [ih ht]

theorem encode (l : List V) (S : Finset V) (hc : S.card = l.length+2) (hs : ∀ z ∈ l, z ∈ S) :
    ∃ F, Tree S F ∧ Reads F l ∧ ∀ z ∈ S, deg F z = l.count z + 1 := by
  induction l generalizing S with
  | nil =>
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp hc
    obtain ⟨e,he⟩ := edge_exists ne
    have hx : x ∉ ({y}:Finset V) := by simp [ne]
    have hy : y ∈ ({y}:Finset V) := mem_singleton_self _
    have hd := degree_attach (singleton y).toForest hx hy he
    refine ⟨_,attach (singleton y) hx hy he,Reads.stop (by simp),?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · simpa using hd.1
    · obtain rfl := mem_singleton.mp hz
      simpa [deg] using hd.2 _ hy
  | cons y l ih =>
    have hmiss : (S \ (y::l).toFinset).Nonempty := by
      rw [sdiff_nonempty]
      intro h
      have h' := (card_le_card h).trans (List.toFinset_card_le _)
      omega
    let x := (S \ (y::l).toFinset).min' hmiss
    obtain ⟨hx,hout⟩ := mem_sdiff.mp (min'_mem _ hmiss)
    have hy := hs y (List.mem_cons_self)
    have habs : x ∉ y::l := by exact fun h => hout (List.mem_toFinset.mpr h)
    have hne : x ≠ y := fun he => habs (by simp [he])
    have hy' : y ∈ S.erase x := mem_erase.mpr ⟨hne.symm,hy⟩
    have ht (z : V) (h : z ∈ l) : z ∈ S.erase x := by
      have h' : z ∈ y::l := List.mem_cons_of_mem _ h
      exact mem_erase.mpr ⟨fun e => habs (e ▸ h'),hs z h'⟩
    have hc' : (S.erase x).card = l.length+2 := by
      rw [card_erase_of_mem hx,hc,List.length_cons];omega
    obtain ⟨F,hF,hr,hd⟩ := ih (S.erase x) hc' ht
    obtain ⟨e,he⟩ := edge_exists hne
    have hx' : x ∉ S.erase x := notMem_erase _ _
    have tree := attach hF hx' hy' he
    rw [insert_erase hx] at tree
    obtain ⟨h₁,h₂⟩ := degree_attach hF.toForest hx' hy' he
    have degs (z : V) (hz : z ∈ S) : deg (insert e F) z = (y::l).count z+1 := by
      by_cases hzx : z=x
      · rw [hzx,h₁,List.count_eq_zero.mpr habs]
      have hmem := mem_erase.mpr ⟨hzx,hz⟩
      rw [h₂ z hmem,hd z hmem,List.count_cons]
      simp only [beq_iff_eq]
      omega
    refine ⟨_,tree,Reads.peel ?_ h₁ ?_ (mem_insert_self e _) he ?_,degs⟩
    · have h := tree.size
      rw [List.length_cons] at hc
      omega
    · intro z hz
      have hm : z ∈ S := by
        by_contra h
        rw [tree.absent h] at hz
        contradiction
      rw [degs z hm] at hz
      exact min'_le _ z (mem_sdiff.mpr ⟨hm,fun h =>
        List.count_eq_zero.mp (show (y::l).count z=0 by omega) (List.mem_toFinset.mp h)⟩)
    · rwa [erase_insert (hF.fresh hx' he)]

theorem count [Fintype V] (S : Finset V) (hs : S.Nonempty) :
    S.card^(S.card-2) ≤ (trees S).card := by
  classical
  by_cases h : S.card=1
  · rw [h,one_pow]
    obtain ⟨x,rfl⟩ := card_eq_one.mp h
    exact card_pos.mpr ⟨∅,mem_filter.mpr ⟨mem_univ _,singleton x⟩⟩
  have hc := card_pos.mpr hs
  let code (f : Fin (S.card-2) → ↥S) := List.ofFn (fun i => (f i).val)
  have en (f : Fin (S.card-2) → ↥S) : ∃ F : ↥(trees S), Reads F.1 (code f) := by
    have hl : S.card = (code f).length+2 := by rw [show (code f).length=S.card-2 by simp [code]];omega
    have hm (z : V) (hz : z ∈ code f) : z ∈ S := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact (f i).property
    obtain ⟨F,hF,hr,_⟩ := encode _ S hl hm
    exact ⟨⟨F,mem_filter.mpr ⟨mem_univ _,hF⟩⟩,hr⟩
  choose f hf using en
  have hin : Function.Injective f := by
    intro a b hab
    have h₁ := hf a
    rw [hab] at h₁
    have e := List.ofFn_injective (unique h₁ (hf b))
    exact funext fun i => Subtype.ext (congrFun e i)
  simpa using Fintype.card_le_of_injective f hin
end AdderBounds.Graph.Clique
