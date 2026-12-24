module
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Preimage

/-! # Equal-target Erdős–Rado
The transfinite greedy branch and its terminating colour-table code are
the construction of Erdős–Rado, *A partition calculus in set theory*
(1956), Theorem 39, pp. 467–470. We work with total finite-set colourings
and restrict the arity in the induction. -/
@[expose] public section
open scoped Cardinal Ordinal
open Set Cardinal
universe u
namespace OrdinalGraphEmbeddings
namespace ErdosRado

open Classical

variable {I X L : Type u} [LinearOrder I] [WellFoundedLT I]
  [LinearOrder X] [WellFoundedLT X]

noncomputable def candidates (c : Finset X → L) (x : X) (i : I)
    (f : Iio i → X) : Set X := by
  classical
  exact {y | (∀ j, f j < y) ∧
    ∀ B : Finset (Iio i), c (insert y (B.image f)) = c (insert x (B.image f))}

noncomputable def branch (c : Finset X → L) (x : X) : I → X := by
  classical
  exact wellFounded_lt.fix (fun i f ↦
    let s := candidates c x i (fun j ↦ f j.1 j.2)
    if h : s.Nonempty then wellFounded_lt.min s h else x)

theorem branch_eq (c : Finset X → L) (x : X) (i : I) :
    branch c x i =
      if h : (candidates c x i (fun j ↦ branch c x j.1)).Nonempty then
        wellFounded_lt.min (candidates c x i (fun j ↦ branch c x j.1)) h else x := by
  classical
  rw [branch, WellFounded.fix_eq]

theorem endpoint_mem (c : Finset X → L) (x : X) (i : I)
    (h : ∀ j : I, j < i → branch c x j < x) :
    x ∈ candidates c x i (fun j ↦ branch c x j.1) := by
  classical
  exact ⟨fun j ↦ h j.1 j.2, fun _ ↦ rfl⟩

theorem branch_mem (c : Finset X → L) (x : X) (i : I)
    (h : ∀ j : I, j < i → branch c x j < x) :
    branch c x i ∈ candidates c x i (fun j ↦ branch c x j.1) := by
  classical
  let S := candidates c x i (fun j ↦ branch c x j.1)
  have hn : S.Nonempty := ⟨x, endpoint_mem c x i h⟩
  rw [branch_eq, dite_eq_left hn]
  exact wellFounded_lt.min_mem S hn

theorem branch_le (c : Finset X → L) (x : X) (i : I)
    (h : ∀ j : I, j < i → branch c x j < x) : branch c x i ≤ x := by
  classical
  have hx := endpoint_mem c x i h
  rw [branch_eq, dite_eq_left ⟨x,hx⟩]
  exact le_of_not_gt (wellFounded_lt.not_lt_min _ hx)

noncomputable def table (c : Finset X → L) (x : X) (i : I) :
    Finset (Iio i) → L := by
  classical
  exact fun B ↦ c (insert x (B.image (fun j ↦ branch c x j.1)))

/-- Same colour table before a common stopping index implies equal branches
up to that index, hence equal endpoints. -/
theorem terminating_code_inj (c : Finset X → L) (x z : X) (i : I)
    (hx : ∀ j : I, j < i → branch c x j < x)
    (hz : ∀ j : I, j < i → branch c z j < z)
    (hx' : branch c x i = x) (hz' : branch c z i = z)
    (ht : table c x i = table c z i) : x = z := by
  classical
  have hs : ∀ a : I, a ≤ i → branch c x a = branch c z a := by
    intro a
    apply (wellFounded_lt (α:=I)).induction a
    intro a ih ha
    have hpre : (fun j : Iio a ↦ branch c x j.1) = (fun j : Iio a ↦ branch c z j.1) :=
      funext (fun j ↦ ih j.1 j.2 (j.2.le.trans ha))
    let liftIdx : Iio a → Iio i := fun j ↦ ⟨j.1,j.2.trans_le ha⟩
    have ht' : table c x a = table c z a := by
      funext B
      have he := congrFun ht (B.image liftIdx)
      simpa [table, Finset.image_image, Function.comp_def, liftIdx] using he
    have hca : candidates c x a (fun j ↦ branch c x j.1) =
        candidates c z a (fun j ↦ branch c z j.1) := by
      ext y
      change ((∀ j : Iio a, branch c x j.1 < y) ∧
        ∀ B : Finset (Iio a), c (insert y (B.image (fun j ↦ branch c x j.1))) = table c x a B) ↔
        ((∀ j : Iio a, branch c z j.1 < y) ∧
        ∀ B : Finset (Iio a), c (insert y (B.image (fun j ↦ branch c z j.1))) = table c z a B)
      rw [hpre,ht']
      simp only [congrFun hpre]
    have hn : (candidates c x a (fun j ↦ branch c x j.1)).Nonempty :=
      ⟨x,endpoint_mem c x a (fun j hj ↦ hx j (hj.trans_le ha))⟩
    have hn' : (candidates c z a (fun j ↦ branch c z j.1)).Nonempty := ⟨z,endpoint_mem c z a (fun j hj ↦ hz j (hj.trans_le ha))⟩
    rw [branch_eq,branch_eq,dite_eq_left hn,dite_eq_left hn']
    simp only [hca]
  rw [← hx', ← hz']
  exact hs i le_rfl


theorem finset_cardinal_le {T : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hT : #T ≤ κ) :
    #(Finset T) ≤ κ := by
  classical
  exact (mk_le_of_surjective (List.toFinset_surjective (α:=T))).trans
    ((mk_list_le_max T).trans (max_le hκ hT))

/-- There is a branch running through the full initial ordinal of κ⁺.
The list of stopping codes has size at most 2^κ. -/
theorem long_branch (c : Finset X → L) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hL : #L ≤ κ) (hX : 2^κ < #X)
    (hI : #I = Order.succ κ) (hsmall : ∀ i : I, #(Iio i) ≤ κ) :
    ∃ x : X, ∀ i : I, branch c x i < x := by
  classical
  by_contra! H
  let bad (x : X) : Set I := {i | ¬ branch c x i < x}
  have nonempty (x : X) : (bad x).Nonempty := (H x).imp (fun _ h ↦ not_lt.mpr h)
  let stop (x : X) := wellFounded_lt.min (bad x) (nonempty x)
  have hprev (x : X) (j : I) (hj : j < stop x) : branch c x j < x := by
    by_contra hh
    exact wellFounded_lt.not_lt_min (bad x) (show j ∈ bad x from hh) hj
  have hstop (x : X) : branch c x (stop x) = x := by
    have hbad := wellFounded_lt.min_mem (bad x) (nonempty x)
    exact (branch_le c x (stop x) (hprev x)).antisymm (le_of_not_gt hbad)
  let code (x : X) : Σ i : I, Finset (Iio i) → L := ⟨stop x,table c x (stop x)⟩
  have hinj : Function.Injective code := by
    intro x z h
    have hx := hprev x
    have hz := hprev z
    have hx' := hstop x
    have hz' := hstop z
    change (⟨stop x, table c x (stop x)⟩ : Σ i : I, Finset (Iio i) → L) =
      ⟨stop z, table c z (stop z)⟩ at h
    generalize hi : stop x = i at hx hx' h
    generalize hj : stop z = j at hz hz' h
    have hij : i=j := congrArg Sigma.fst h
    clear hi hj
    subst j
    exact terminating_code_inj c x z i hx hz hx' hz' (eq_of_heq (Sigma.mk.inj h).2)
  have ht (i : I) : #(Finset (Iio i) → L) ≤ 2^κ := by
    rw [mk_arrow, lift_id, lift_id, ← power_self_eq hκ]
    apply (power_le_power_right hL).trans
    exact power_le_power_left (ne_of_gt (aleph0_pos.trans_le hκ)) (finset_cardinal_le hκ (hsmall i))
  have hpow : κ ≤ 2^κ := (cantor κ).le
  have hi : #I ≤ 2^κ := hI ▸ Order.succ_le_of_lt (cantor κ)
  have hcard : #(Σ i : I, Finset (Iio i) → L) ≤ 2^κ := by
    have : Nonempty I := Cardinal.mk_ne_zero_iff.mp (by rw [hI]; exact ne_of_gt (aleph0_pos.trans_le (hκ.trans (Order.le_succ κ))))
    rw [mk_sigma]
    calc
      _ ≤ #I * ⨆ i, #(Finset (Iio i) → L) := sum_le_mk_mul_iSup _
      _ ≤ (2^κ) * (2^κ) := mul_le_mul' hi (ciSup_le ht)
      _ = _ := mul_eq_self (hκ.trans hpow)
  exact hX.not_ge ((mk_le_of_injective hinj).trans hcard)

theorem strict_branch (c : Finset X → L) (x : X)
    (hx : ∀ i : I, branch c x i < x) : StrictMono (branch c x : I → X) :=
  fun a b hab ↦ (branch_mem c x b (fun j _ ↦ hx j)).1 ⟨a,hab⟩



/-- Pull a finite subset of an injective image back, preserving size. -/
theorem finite_preimage {A B : Type u} (f : A → B) (hf : Function.Injective f)
    (S : Set A) (D : Finset B) (hD : (D : Set B) ⊆ f '' S) :
    ∃ E : Finset A, (E : Set A) ⊆ S ∧ E.card=D.card ∧ E.image f = D := by
  classical
  let E := D.preimage f hf.injOn
  have he : E.image f = D := by
    rw [Finset.image_preimage]
    apply Finset.filter_true_of_mem
    intro b hb
    obtain ⟨a,_,ha⟩ := hD hb
    exact ⟨a,ha⟩
  refine ⟨E,?_,?_,he⟩
  · intro a ha
    obtain ⟨b,hb,heq⟩ := hD (Finset.mem_preimage.mp ha)
    exact (hf heq) ▸ hb
  · rw [← he,Finset.card_image_of_injective _ hf]

noncomputable def tower (κ : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => κ
  | n+1 => 2 ^ tower κ n

theorem tower_ge (κ : Cardinal.{u}) (n : ℕ) : κ ≤ tower κ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (cantor (tower κ n)).le

/-- Equal-target cardinal relation for arity n+1, from the greedy branch
construction and infinite pigeonhole. -/
theorem equal_target_cardinal {L : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hL : #L ≤ κ) (n : ℕ) :
    ∀ (X : Type u) [LinearOrder X] [WellFoundedLT X],
      Order.succ (tower κ n) ≤ #X → ∀ c : Finset X → L,
      ∃ S : Set X, Order.succ κ ≤ #S ∧ ∃ q : L,
        ∀ B : Finset X, B.card=n+1 → (B : Set X) ⊆ S → c B=q := by
  classical
  induction n with
  | zero =>
    intro X _ _ hX c
    have hX' : Order.succ κ ≤ #X := hX
    obtain ⟨q,hq⟩ := infinite_pigeonhole_card (fun x : X ↦ c {x})
      (Order.succ κ) hX' (hκ.trans (Order.le_succ κ))
      (by rw [(isRegular_succ hκ).cof_ord];exact hL.trans_lt (Order.lt_succ κ))
    refine ⟨_,hq,q,?_⟩
    intro B hB hsub
    obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp hB
    exact hsub (Finset.mem_singleton_self b)
  | succ n ih =>
    intro X _ _ hX c
    let : DecidableEq X := fun _ _ ↦ Classical.propDecidable _
    let μ := tower κ n
    have hμ : ℵ₀ ≤ μ := hκ.trans (tower_ge κ n)
    have hLμ : #L ≤ μ := hL.trans (tower_ge κ n)
    let I := (Order.succ μ).ord.ToType
    have hI : #I = Order.succ μ := mk_ord_toType _
    have hsmall : ∀ i : I, #(Iio i) ≤ μ := by
      intro i
      have h := mk_Iio_lt i (by rw [hI]; simp [I])
      rw [hI] at h
      exact Order.le_of_lt_succ h
    obtain ⟨x,hx⟩ := long_branch (I:=I) c hμ hLμ
      ((Order.lt_succ (2^μ)).trans_le hX) hI hsmall
    let f : I → X := branch c x
    have hf : StrictMono f := strict_branch c x hx
    let d (B : Finset I) := c (insert x (B.image f))
    obtain ⟨S,hS,q,hmono⟩ := ih I hI.ge d
    refine ⟨f '' S,?_,q,?_⟩
    · rw [mk_image_eq hf.injective];exact hS
    · intro B hB hsub
      obtain ⟨E,hES,hEc,rfl⟩ := finite_preimage f hf.injective S B hsub
      have hcard := hEc.trans hB
      have hE : E.Nonempty := Finset.card_pos.mp (by omega)
      let a := E.max' hE
      have ha : a ∈ E := Finset.max'_mem _ _
      let F := E.erase a
      have hF : F.card=n+1 := by rw [Finset.card_erase_of_mem ha,hcard]; omega
      have hFa (j : I) (hj : j ∈ F) : j<a := by
        have h := Finset.mem_erase.mp hj
        exact lt_of_le_of_ne (Finset.le_max' E j h.2) h.1
      let G : Finset (Iio a) := F.attach.image (fun j : F ↦ ⟨j.1,hFa j.1 j.2⟩)
      have hG : G.image (fun j ↦ branch c x j.1)=F.image f := by
        ext y
        simp [G, f]
        exact ⟨fun ⟨a,ha,_,h⟩ ↦ ⟨a,ha,h⟩,fun ⟨a,ha,h⟩ ↦ ⟨a,ha,hFa a ha,h⟩⟩
      have hcompat := (branch_mem c x a (fun j _ ↦ hx j)).2 G
      have hcompat' : c (insert (f a) (F.image f))=d F := by
        unfold d
        rw [← hG]
        convert hcompat using 2 <;> ext y <;> simp [f]
      have hrest : insert a F = E := Finset.insert_erase ha
      have hES' : (F : Set I) ⊆ S := fun _ hj ↦ hES (Finset.mem_of_mem_erase hj)
      calc
        c (E.image f) = c (insert (f a) (F.image f)) := by rw [← hrest, Finset.image_insert]
        _ = d F := hcompat'
        _ = q := hmono F hF hES'


end ErdosRado

/-- Manuscript Lemma er: the host is fixed before the colouring, the palette
can be any nonempty type, and the homogeneous set contains a copy of the
whole prescribed ordinal γ. The chosen host is the initial ordinal of
the successor of the (k−1)-fold power-set tower. -/
theorem erdosRado (k : ℕ) (hk : 0<k) (L : Type u) [Nonempty L] (γ : Ordinal.{u}) :
    ∃ θ : Ordinal.{u}, ∀ color : {B : Finset (Set.Iio θ) // B.card=k} → L,
      ∃ f : Set.Iio γ ↪o Set.Iio θ, ∃ q : L,
        ∀ (B : Finset (Set.Iio θ)) (hB : B.card=k),
          (↑B : Set (Set.Iio θ)) ⊆ Set.range f → color ⟨B,hB⟩=q := by
  classical
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let κ : Cardinal.{u} := max ℵ₀ (max #L γ.card)
  have hκ : ℵ₀≤κ := le_max_left ..
  have hL : #L≤κ := (le_max_left ..).trans (le_max_right ..)
  have hγ : γ.card≤κ := (le_max_right ..).trans (le_max_right ..)
  let θ := (Order.succ (ErdosRado.tower κ n)).ord
  refine ⟨θ,?_⟩
  intro color
  let X := θ.ToType
  let e : X ≃o Set.Iio θ := Ordinal.ToType.mk.symm
  let c (B : Finset X) : L :=
    if h : B.card=n+1 then color ⟨B.map e.toOrderEmbedding.toEmbedding,by simpa using h⟩
    else Classical.choice inferInstance
  obtain ⟨S,hS,q,hmono⟩ := ErdosRado.equal_target_cardinal hκ hL n X (by simp [X, θ]) c
  let δ : Ordinal.{u} := Ordinal.type (α:=S) LT.lt
  have hδ : γ<δ := by
    by_contra! h
    have hc := Ordinal.card_le_card h
    change (Ordinal.type (α:=S) LT.lt).card ≤ γ.card at hc
    rw [Ordinal.card_type] at hc
    exact (Order.lt_succ κ).not_ge (hS.trans (hc.trans hγ))
  let p (i : Set.Iio γ) : S := Ordinal.enum (α:=S) LT.lt ⟨i.1,i.2.trans hδ⟩
  have hp : StrictMono p := fun i j hij ↦ Ordinal.enum_lt_enum.mpr hij
  let f : Set.Iio γ ↪o Set.Iio θ := OrderEmbedding.ofStrictMono (fun i ↦ e (p i).1)
    (fun i j hij ↦ e.strictMono (hp hij))
  refine ⟨f,q,?_⟩
  intro B hB hsub
  let D : Finset X := B.map e.symm.toOrderEmbedding.toEmbedding
  have hD : D.card=n+1 := by simpa [D] using hB
  have hDS : (D : Set X) ⊆ S := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨i,hi⟩ := hsub hb
    have hi' : e (p i).1=b := hi
    change e.symm b ∈ S
    rw [← hi',e.symm_apply_apply]
    exact (p i).2
  have hm := hmono D hD hDS
  have hmap : D.map e.toOrderEmbedding.toEmbedding=B := by
    unfold D
    rw [Finset.map_map]
    have he : e.symm.toOrderEmbedding.toEmbedding.trans e.toOrderEmbedding.toEmbedding = Function.Embedding.refl _ := by
      apply Function.Embedding.ext;intro b;exact e.apply_symm_apply b
    rw [he,Finset.map_refl]
  unfold c at hm
  rw [dite_eq_left hD] at hm
  have harg :
      (⟨D.map e.toOrderEmbedding.toEmbedding,by simpa using hD⟩ :
        {B : Finset (Set.Iio θ) // B.card=n+1}) = ⟨B,hB⟩ := Subtype.ext hmap
  rwa [harg] at hm


end OrdinalGraphEmbeddings
