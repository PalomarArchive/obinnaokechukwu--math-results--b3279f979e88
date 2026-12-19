module

public import AdderBounds.Pruefer

@[expose] public section

/-! # Forest weights by the component containing one chosen vertex
Unions of disjoint pieces are injective and preserve the intended product weight.
-/
noncomputable section
open Finset
open scoped Classical
namespace AdderBounds.Graph.Clique
variable {V : Type} [LinearOrder V] [Fintype V]
open scoped Classical in
def woods (S : Finset V) := univ.filter (Forest S)
def weight (S : Finset V) (F : Finset (Label V)) := (5:ℝ)^S.card*(1/5:ℝ)^F.card
def scaled (S : Finset V) := ∑ F ∈ woods S, weight S F
def term (n j : ℕ) := 5*(n.choose j)*(j+1)^(j-1)
def recurrence (T : ℕ → ℕ) (n : ℕ) :=
    T (n+1) = ∑ j ∈ range (n+1), term n j * T (n-j)

section
variable {S T U : Finset V} {F G F' G' : Finset (Label V)}
omit [Fintype V]

private theorem outside {A B : Finset V} : Disjoint A (B \ A) :=
  disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h

private theorem edge_disjoint (h : Forest S F) (g : Forest T G) (hd : Disjoint S T) :
    Disjoint F G :=
  disjoint_left.mpr fun e he he' => disjoint_left.mp hd (h.inside e he).1 (g.inside e he').1

private theorem extend (h : Forest S F) (g : Forest T G) (hd : Disjoint S T)
    {e : Label V} (he : e ∈ F) :
    ∃ f : V → Bool, ∀ a ∈ F ∪ G, f a.val.1 ≠ f a.val.2 ↔ a=e := by
  obtain ⟨f,hf⟩ := h.cut e he
  refine ⟨fun x => if x ∈ S then f x else false,?_⟩
  intro a ha
  rcases mem_union.mp ha with ha|ha
  · simpa only [ite_eq_left (h.inside a ha).1,ite_eq_left (h.inside a ha).2] using hf a ha
  · have h₁ := disjoint_right.mp hd (g.inside a ha).1
    have h₂ := disjoint_right.mp hd (g.inside a ha).2
    have hne : a ≠ e := fun heq => disjoint_left.mp (edge_disjoint h g hd) he (heq ▸ ha)
    simp [h₁,h₂,hne]

private theorem join (h : Forest S F) (g : Forest T G) (hd : Disjoint S T) :
    Forest (S ∪ T) (F ∪ G) := by
  constructor
  · intro e he
    rcases mem_union.mp he with hm|hm
    · exact ⟨mem_union_left _ (h.inside e hm).1,mem_union_left _ (h.inside e hm).2⟩
    · exact ⟨mem_union_right _ (g.inside e hm).1,mem_union_right _ (g.inside e hm).2⟩
  · intro e he
    rcases mem_union.mp he with hm|hm
    · exact extend h g hd hm
    · rw [union_comm];exact extend g h hd.symm hm

private theorem determine {x : V} (hx : x ∈ S) (hx' : x ∈ T) (h : Tree S F)
    (g : Forest T F') (g' : Forest (U \ T) G') (e : F ∪ G = F' ∪ G') : S ⊆ T := by
  let c (v : V) := decide (v ∈ T)
  have hc (a : Label V) (ha : a ∈ F) : c a.val.1=c a.val.2 := by
    have hm : a ∈ F' ∪ G' := e ▸ mem_union_left G ha
    rcases mem_union.mp hm with hf|hg
    · simp [c,(g.inside a hf).1,(g.inside a hf).2]
    · simp [c,(mem_sdiff.mp (g'.inside a hg).1).2,(mem_sdiff.mp (g'.inside a hg).2).2]
  intro y hy
  have he := h.mono c hc x hx y hy
  simpa [c,hx'] using he

private theorem split_eq {x : V} (hx : x ∈ S) (hx' : x ∈ T) (h : Tree S F)
    (h' : Forest (U \ S) G) (g : Tree T F') (g' : Forest (U \ T) G')
    (e : F ∪ G = F' ∪ G') : S=T ∧ F=F' ∧ G=G' := by
  have he : S=T := Subset.antisymm (determine hx hx' h g.toForest g' e)
    (determine hx' hx g h.toForest h' e.symm)
  subst T
  have hd := outside (A:=S) (B:=U)
  have h₁ := edge_disjoint h.toForest g' hd
  have h₂ := edge_disjoint g.toForest h' hd
  refine ⟨rfl,?_,?_⟩
  · ext a
    have ha := congrArg (fun s => a ∈ s) e
    have hc : a ∈ F → a ∈ G' → False := fun u v => disjoint_left.mp h₁ u v
    have hc' : a ∈ F' → a ∈ G → False := fun u v => disjoint_left.mp h₂ u v
    simp only [mem_union,eq_iff_iff] at ha
    tauto
  · ext a
    have ha := congrArg (fun s => a ∈ s) e
    have hc : a ∈ F → a ∈ G' → False := fun u v => disjoint_left.mp h₁ u v
    have hc' : a ∈ F' → a ∈ G → False := fun u v => disjoint_left.mp h₂ u v
    simp only [mem_union,eq_iff_iff] at ha
    tauto

private theorem multiply (hs : S ⊆ U) (h : Tree S F) (g : Forest (U \ S) G) :
    weight U (F ∪ G) = 5*weight (U \ S) G := by
  have hd : Disjoint S (U \ S) := outside
  have hc : U.card = S.card+(U \ S).card := by
    rw [←card_union_of_disjoint hd,union_sdiff_of_subset hs]
  rw [weight,weight,card_union_of_disjoint (edge_disjoint h.toForest g hd),hc,←h.size,
    pow_add,pow_succ (5:ℝ) F.card,pow_add (1/5:ℝ),one_div,inv_pow,inv_pow]
  field_simp

end

private abbrev Part (V : Type) [LinearOrder V] :=
  Σ _ : Finset V, Finset (Label V) × Finset (Label V)
private def parts (U : Finset V) (x : V) : Finset (Part V) :=
  (U.erase x).powerset.sigma (fun S => trees (insert x S) ×ˢ woods (U \ insert x S))
private def total (a : Part V) := a.2.1 ∪ a.2.2

private theorem info {U : Finset V} {x : V} {p : Part V} (h : p ∈ parts U x) :
    p.1 ⊆ U.erase x ∧ Tree (insert x p.1) p.2.1 ∧ Forest (U \ insert x p.1) p.2.2 := by
  obtain ⟨hs,hfg⟩ := mem_sigma.mp h
  obtain ⟨hf,hg⟩ := mem_product.mp hfg
  exact ⟨mem_powerset.mp hs,(mem_filter.mp hf).2,(mem_filter.mp hg).2⟩

private theorem injective (U : Finset V) (x : V) : Set.InjOn (total (V:=V)) {p : Part V | p ∈ parts U x} := by
  rintro ⟨S,F,G⟩ h ⟨T,F',G'⟩ h' e
  obtain ⟨hs,hf,hg⟩ := info h
  obtain ⟨ht,hf',hg'⟩ := info h'
  have hne : x ∉ S := fun he => notMem_erase _ _ (hs he)
  have hne' : x ∉ T := fun he => notMem_erase _ _ (ht he)
  obtain ⟨h₀,h₁,h₂⟩ := split_eq (mem_insert_self _ _) (mem_insert_self _ _) hf hg hf' hg' e
  change insert x S = insert x T at h₀
  have hst := congrArg (fun s : Finset V => s.erase x) h₀
  simp only [erase_insert hne,erase_insert hne'] at hst
  change F=F' at h₁
  change G=G' at h₂
  rw [hst,h₁,h₂]

theorem pieces (U : Finset V) (x : V) (hx : x ∈ U) :
    (∑ S ∈ (U.erase x).powerset, ((S.card+1:ℕ)^((S.card+1)-2):ℕ) *
      (5*scaled (U \ insert x S))) ≤ scaled U := by
  have hs (p : Part V) (hp : p ∈ parts U x) : insert x p.1 ⊆ U :=
    insert_subset hx ((info hp).1.trans (erase_subset _ _))
  calc
    _ ≤ ∑ p ∈ parts U x, 5*weight (U \ insert x p.1) p.2.2 := by
      unfold parts
      rw [sum_sigma]
      refine sum_le_sum fun S hS => ?_
      rw [sum_product]
      have hne : x ∉ S := fun he => notMem_erase _ _ (mem_powerset.mp hS he)
      have hc := count (insert x S) (insert_nonempty _ _)
      rw [card_insert_of_notMem hne] at hc
      simp only [sum_const,nsmul_eq_mul,scaled,mul_sum]
      exact sum_le_sum fun G _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
        (by unfold weight; positivity)
    _ ≤ scaled U := by
      refine sum_le_sum_of_injOn total (injective U x) ?_ ?_ (fun _ _ _ => by unfold weight;positivity)
      · intro F h
        obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        obtain ⟨_,hf,hg⟩ := info hp
        have he := join hf.toForest hg outside
        rw [union_sdiff_of_subset (hs p hp)] at he
        exact mem_filter.mpr ⟨mem_univ _,he⟩
      · intro p hp
        exact (multiply (hs p hp) (info hp).2.1 (info hp).2.2).symm.le

theorem certify (T : ℕ → ℕ) (b : ℕ) (h0 : T 0=1)
    (hs : ∀ n < b, recurrence T n) (U : Finset V) (hu : U.card ≤ b) :
    (T U.card : ℝ) ≤ scaled U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · have he : (∅ : Finset (Label V)) ∈ woods ∅ :=
        mem_filter.mpr ⟨mem_univ _,⟨by simp,by simp⟩⟩
      refine le_trans ?_ (single_le_sum (f:=weight ∅) (fun _ _ => by unfold weight; positivity) he)
      simp [weight,h0]
    let n := (U.erase x).card
    have hh : U.card=n+1 := (card_erase_add_one hx).symm
    refine le_trans ?_ (pieces U x hx)
    let f (j : ℕ) := ((j+1)^(j-1):ℕ)*(5*(T (n-j) : ℝ))
    calc
      _ = ∑ S ∈ (U.erase x).powerset, f S.card := by
        rw [sum_powerset_apply_card f,hh,hs n (by omega),Nat.cast_sum]
        refine sum_congr rfl fun j _ => ?_
        dsimp only [f,term,n]
        push_cast
        ring
      _ ≤ _ := by
        refine sum_le_sum fun S hS => ?_
        have hsub := mem_powerset.mp hS
        have hne : x ∉ S := fun h => notMem_erase _ _ (hsub h)
        have he := insert_subset hx (hsub.trans (erase_subset _ _))
        have hc : (U \ insert x S).card=n-S.card := by
          rw [card_sdiff_of_subset he,hh,card_insert_of_notMem hne]; omega
        have hlt : U \ insert x S ⊂ U :=
          ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 (mem_insert_self _ _)⟩
        have bound := ih _ hlt (by omega)
        rw [hc] at bound
        unfold f
        rw [show S.card+1-2=S.card-1 by omega]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (by norm_num))
          (Nat.cast_nonneg _)

theorem cover : scaled (univ : Finset V) ≤
    (5:ℝ)^Fintype.card V * growth (arrow (V:=V)) (1/5) := by
  rw [scaled,growth,mul_sum]
  simp only [weight,card_univ]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro F hF
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),acyclic (mem_filter.mp hF).2⟩

end AdderBounds.Graph.Clique
