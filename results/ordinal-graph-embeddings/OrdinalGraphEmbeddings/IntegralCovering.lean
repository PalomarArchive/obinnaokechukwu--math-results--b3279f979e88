module
public import OrdinalGraphEmbeddings.FullCuts
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
import all OrdinalGraphEmbeddings.FiniteCuts
import all OrdinalGraphEmbeddings.DecisiveCoordinates
import all OrdinalGraphEmbeddings.SeparatedOrderGeometry
import all OrdinalGraphEmbeddings.CutNecessity

/-! # Actual repeated comparisons and finite integral covers

A weight is the number of physical copies of a coordinate order.
The least finite number of well-orders is recorded in `ℕ∞`, with
infinity for an empty feasible family. -/
@[expose] public section
open scoped BigOperators
namespace OrdinalGraphEmbeddings
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V]

def IntegralCover (H : Finset (Finset V)) (b : ℕ) (m : V → ℕ) : Prop :=
  ∀ S ∈ H, b ≤ ∑ i ∈ S, m i

noncomputable def tau_b (H : Finset (Finset V)) (b : ℕ) : ℕ :=
  sInf {t | ∃ m : V → ℕ, IntegralCover H b m ∧ ∑ i, m i=t}

omit [Fintype V] [DecidableEq V] in
theorem integral_constant_cover (H : Finset (Finset V)) (b : ℕ)
    (hH : ∀ S∈H,S.Nonempty) : IntegralCover H b (fun _=>b) := by
  intro S hS
  have hc := Finset.card_pos.mpr (hH S hS)
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact Nat.le_mul_of_pos_left b hc

omit [DecidableEq V] in
theorem tau_b_attained (H : Finset (Finset V)) (b : ℕ)
    (hH : ∀ S∈H,S.Nonempty) :
    ∃ m : V→ℕ, IntegralCover H b m ∧ ∑ i,m i=tau_b H b := by
  change tau_b H b ∈ {t | ∃ m : V → ℕ, IntegralCover H b m ∧ ∑ i,m i=t}
  unfold tau_b
  apply Nat.sInf_mem
  exact ⟨_,fun _=>b,integral_constant_cover H b hH,rfl⟩

omit [DecidableEq V] in
theorem tau_b_le {H : Finset (Finset V)} {b : ℕ} {m : V→ℕ}
    (h : IntegralCover H b m) : tau_b H b≤∑ i,m i :=
  Nat.sInf_le ⟨m,h,rfl⟩

end OrdinalGraphEmbeddings

namespace OrdinalGraphEmbeddings
open scoped BigOperators

def cutSides {r : ℕ} (A : CutFamily r) : Finset (Finset (Fin r)) :=
  A.biUnion Subtype.val

theorem cutSides_mem {r : ℕ} (A : CutFamily r) (S : Finset (Fin r)) :
    S∈cutSides A ↔ ∃ D∈A,S∈D.val := Finset.mem_biUnion

theorem cutSides_nonempty_members {r : ℕ} (A : CutFamily r) :
    ∀ S∈cutSides A,S.Nonempty := by
  intro S hS
  obtain ⟨D,_,hD⟩ := (cutSides_mem A S).mp hS
  obtain ⟨P,hP,hPc,h⟩ := D.property
  rw [h] at hD
  rcases Finset.mem_insert.mp hD with he|he
  · exact he.symm ▸ hP
  · exact (Finset.mem_singleton.mp he).symm ▸ hPc

structure RepeatedRepresentation {V : Type u} (G : SimpleGraph V) (b s : ℕ) where
  orders : Fin s → V → V → Prop
  wellOrdered : ∀ i, IsWellOrder V (orders i)
  compares : ∀ {x y}, G.Adj x y → b ≤ (comparisonSide orders x y).card

noncomputable def D_b {V : Type u} (G : SimpleGraph V) (b : ℕ) : ℕ∞ :=
  sInf {t | ∃ s : ℕ, Nonempty (RepeatedRepresentation G b s) ∧ t=(s:ℕ∞)}

theorem D_b_le {V : Type u} {G : SimpleGraph V} {b s : ℕ}
    (rep : RepeatedRepresentation G b s) : D_b G b≤(s:ℕ∞) :=
  sInf_le ⟨s,⟨rep⟩,rfl⟩

theorem D_b_lower {V : Type u} {G : SimpleGraph V} {b : ℕ} {t : ℕ∞}
    (h : ∀ s (_rep : RepeatedRepresentation G b s),t≤(s:ℕ∞)) : t≤D_b G b := by
  apply le_sInf
  rintro _ ⟨s,⟨rep⟩,rfl⟩
  exact h s rep

noncomputable def multiplicity {r s : ℕ} (φ : Fin s→Fin r) (i : Fin r) : ℕ :=
  (Finset.univ.filter (fun j=>φ j=i)).card

theorem multiplicity_sum_side {r s : ℕ} (φ : Fin s→Fin r) (S : Finset (Fin r)) :
    ∑ i∈S,multiplicity φ i=(coordinatePreimage φ S).card := by
  classical
  let T := coordinatePreimage φ S
  have h : ∀ j∈T,φ j∈S := fun j hj=>(Finset.mem_filter.mp hj).2
  have hsum : ∑ i∈S,(T.filter (fun j=>φ j=i)).card = T.card := by
    simpa using (Finset.sum_fiberwise_of_maps_to h (fun _ : Fin s=>(1:ℕ)))
  change ∑ i∈S,multiplicity φ i=T.card
  rw [←hsum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold multiplicity
  congr 1
  ext j
  simp only [T,coordinatePreimage,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h;exact ⟨h ▸ hi,h⟩
  · exact fun h=>h.2

theorem multiplicity_sum {r s : ℕ} (φ : Fin s→Fin r) :
    ∑ i,multiplicity φ i=s := by
  rw [multiplicity_sum_side]
  simp [coordinatePreimage]

theorem multiplicity_realized {r : ℕ} (m : Fin r→ℕ) :
    ∃ φ : Fin (∑ i,m i)→Fin r, ∀ i,multiplicity φ i=m i := by
  classical
  let e : Fin (∑ i,m i) ≃ (Σ i : Fin r, Fin (m i)) :=
    (finCongr (by rw [Fintype.card_sigma];simp)).trans (Fintype.equivFin _).symm
  let φ : Fin (∑ i,m i)→Fin r := fun j=>(e j).1
  refine ⟨φ,fun i=>?_⟩
  let q : {j // φ j=i} ≃ Fin (m i) :=
    (Equiv.subtypeEquivOfSubtype (p:=fun j : Σ i : Fin r, Fin (m i)=>j.1=i) e).trans
      (Equiv.sigmaSubtype i)
  have h := Fintype.card_congr q
  rw [Fintype.card_fin] at h
  unfold multiplicity
  rw [←Fintype.card_ofFinset (p:={j | φ j=i}) (Finset.univ.filter (fun j=>φ j=i)) (by simp)]
  exact h

theorem repeated_from_cover {r : ℕ} {V : Type u} {G : SimpleGraph V} {A : CutFamily r}
    (rep : CutRepresentation G A) {b : ℕ} {m : Fin r→ℕ}
    (hm : IntegralCover (cutSides A) b m) :
    Nonempty (RepeatedRepresentation G b (∑ i,m i)) := by
  classical
  obtain ⟨φ,hφ⟩ := multiplicity_realized m
  refine ⟨⟨fun j=>rep.orders (φ j),fun j=>rep.wellOrdered (φ j),?_⟩⟩
  intro x y hxy
  obtain ⟨D,hD,hcut⟩ := rep.realizes hxy
  let S := comparisonSide rep.orders x y
  have hS : S∈cutSides A := by
    apply (cutSides_mem A S).mpr
    refine ⟨D,hD,?_⟩
    rw [hcut]
    exact Finset.mem_insert_self _ _
  have hpre : comparisonSide (fun j=>rep.orders (φ j)) x y=coordinatePreimage φ S := by
    ext j
    simp [comparisonSide,coordinatePreimage,S]
  rw [hpre,←multiplicity_sum_side]
  simpa only [hφ] using hm S hS

theorem D_b_le_tau {r : ℕ} {V : Type u} {G : SimpleGraph V} {A : CutFamily r}
    (h : InCutClass G A) (b : ℕ) : D_b G b≤(tau_b (cutSides A) b : ℕ∞) := by
  obtain ⟨rep⟩ := h
  obtain ⟨m,hm,ht⟩ := tau_b_attained (cutSides A) b (cutSides_nonempty_members A)
  obtain ⟨rep'⟩ := repeated_from_cover rep hm
  simpa only [ht] using D_b_le rep'

/-- Every cut side is witnessed on the infinite homogeneous set of the
actual decisive-coordinate lemma. This produces an integral cover from
any repeated representation of the countable canonical graph. -/
theorem integral_cover_from_repeated {r s b : ℕ} (hr : 1≤r)
    (A : CutFamily r)
    (rep : RepeatedRepresentation (separatedCutGraph (X:=ℕ) hr A) b s) :
    ∃ m : Fin r→ℕ, IntegralCover (cutSides A) b m ∧ ∑ i,m i=s := by
  classical
  obtain ⟨M,hM,φ,hφ⟩ := separated_wellOrders_decisiveCoordinates hr rep.orders rep.wellOrdered
  let _ : Infinite M := Set.infinite_coe_iff.mpr hM
  let m := Nat.orderEmbeddingOfSet M
  have hm (n : ℕ) : m n∈M := (Nat.orderEmbeddingOfSet_range M) ▸ ⟨n,rfl⟩
  refine ⟨multiplicity φ,?_,multiplicity_sum φ⟩
  intro S hS
  obtain ⟨D,hD,hSD⟩ := (cutSides_mem A S).mp hS
  obtain ⟨P,hP,hPc,hcut⟩ := D.property
  have hpair : D.val={S,Sᶜ} := by
    rw [hcut] at hSD ⊢
    rcases Finset.mem_insert.mp hSD with h|h
    · rw [h]
    · rw [Finset.mem_singleton.mp h,compl_compl,Finset.pair_comm]
  let prof : Fin r→Bool := fun i=>decide (i∈S)
  let full : Fin r→Bool := fun _=>true
  let x := profileTripleTuple m prof full 0
  let y := profileTripleTuple m prof full 1
  obtain ⟨hxy,_,_,hpat⟩ := profileTripleTuple_patterns m prof full
  have hin : tuplePairIn M x y := fun _=>⟨hm _,hm _⟩
  have hfor (i : Fin r) : x i<y i ↔ i∈S := by
    simpa only [prof,decide_eq_true_eq] using (hpat i).1
  have hrev (i : Fin r) : y i<x i ↔ i∈Sᶜ := by
    rw [Finset.mem_compl,←hfor i]
    exact ⟨fun h=>not_lt_of_gt h,fun h=>lt_of_le_of_ne (le_of_not_gt h) (hxy.1 i).symm⟩
  have hs₁ : comparisonSide (fun i (a b : IncreasingTuple ℕ r)=>a i<b i) x y=S := by
    ext i;exact (comparisonSide_mem _ _ _ _).trans (hfor i)
  have hs₂ : comparisonSide (fun i (a b : IncreasingTuple ℕ r)=>a i<b i) y x=Sᶜ := by
    ext i;exact (comparisonSide_mem _ _ _ _).trans (hrev i)
  have hAdj : (separatedCutGraph (X:=ℕ) hr A).Adj x y := by
    refine ⟨hxy,D,hD,?_⟩
    rw [hpair]
    exact congrArg₂ (fun a b : Finset (Fin r)=>({a,b}:Finset (Finset (Fin r)))) hs₁.symm hs₂.symm
  have hpre : comparisonSide rep.orders x y=coordinatePreimage φ S := by
    ext j
    rw [comparisonSide_mem]
    exact (hφ j x y hxy hin).trans ((hfor _).trans (by simp [coordinatePreimage]))
  have hb := rep.compares hAdj
  rw [hpre,←multiplicity_sum_side] at hb
  exact hb

theorem separatedCutGraph_D_b {r : ℕ} (hr : 1≤r) (A : CutFamily r) (b : ℕ) :
    D_b (separatedCutGraph (X:=ℕ) hr A) b=(tau_b (cutSides A) b : ℕ∞) := by
  apply le_antisymm
  · exact D_b_le_tau (separatedCutGraph_inCutClass hr A) b
  · apply D_b_lower
    intro s rep
    obtain ⟨m,hm,ht⟩ := integral_cover_from_repeated hr A rep
    exact ENat.natCast_le_natCast.mpr (ht ▸ tau_b_le hm)

/-- The value is both an upper bound for every member of the class
and attained by the literal canonical natural graph. -/
theorem repeated_cut_maximum {r : ℕ} (hr : 1≤r) (A : CutFamily r) (b : ℕ) :
    (∀ {V : Type u} (G : SimpleGraph V), InCutClass G A →
      D_b G b≤(tau_b (cutSides A) b:ℕ∞)) ∧
    InCutClass (separatedCutGraph (X:=ℕ) hr A) A ∧
    D_b (separatedCutGraph (X:=ℕ) hr A) b=(tau_b (cutSides A) b:ℕ∞) :=
  ⟨fun _ h=>D_b_le_tau h b,separatedCutGraph_inCutClass hr A,separatedCutGraph_D_b hr A b⟩

theorem separatedCutGraph_has_edge {r : ℕ} (hr : 1≤r) (A : CutFamily r)
    (hA : A.Nonempty) : (separatedCutGraph (X:=ℕ) hr A).edgeSet.Nonempty := by
  classical
  obtain ⟨D,hD⟩ := hA
  obtain ⟨P,_,_,hcut⟩ := D.property
  let prof : Fin r→Bool := fun i=>decide (i∈P)
  let full : Fin r→Bool := fun _=>true
  let e : ℕ ↪o ℕ := (OrderIso.refl ℕ).toOrderEmbedding
  let x := profileTripleTuple e prof full 0
  let y := profileTripleTuple e prof full 1
  obtain ⟨hxy,_,_,hpat⟩ := profileTripleTuple_patterns e prof full
  have hfor (i : Fin r) : x i<y i ↔ i∈P := by
    simpa only [prof,decide_eq_true_eq] using (hpat i).1
  have hrev (i : Fin r) : y i<x i ↔ i∈Pᶜ := by
    rw [Finset.mem_compl,←hfor i]
    exact ⟨fun h=>not_lt_of_gt h,fun h=>lt_of_le_of_ne (le_of_not_gt h) (hxy.1 i).symm⟩
  have hs₁ : comparisonSide (fun i (a b : IncreasingTuple ℕ r)=>a i<b i) x y=P := by
    ext i;exact (comparisonSide_mem _ _ _ _).trans (hfor i)
  have hs₂ : comparisonSide (fun i (a b : IncreasingTuple ℕ r)=>a i<b i) y x=Pᶜ := by
    ext i;exact (comparisonSide_mem _ _ _ _).trans (hrev i)
  refine ⟨s(x,y),?_⟩
  change separatedCutAdj A x y
  exact ⟨hxy,D,hD,hcut.trans (congrArg₂ (fun a b : Finset (Fin r)=>({a,b}:Finset (Finset (Fin r)))) hs₁.symm hs₂.symm)⟩

theorem tau_b_fullCuts {r : ℕ} (hr : 2≤r) (b : ℕ) :
    tau_b (cutSides (fullCoordinateCuts r)) b=b*r := by
  classical
  obtain ⟨m,hm,hmt⟩ := tau_b_attained (cutSides (fullCoordinateCuts r)) b (cutSides_nonempty_members _)
  have hsingle (i : Fin r) : m i≥b := by
    let _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
    obtain ⟨j,hji⟩ := exists_ne i
    let D := coordinateCutOfSide {i} (by simp) ⟨j,by simpa using hji⟩
    have hS : ({i} : Finset (Fin r))∈cutSides (fullCoordinateCuts r) :=
      (cutSides_mem _ _).mpr ⟨D,mem_fullCoordinateCuts D,Finset.mem_insert_self _ _⟩
    simpa using hm {i} hS
  apply le_antisymm
  · have h := tau_b_le (integral_constant_cover (cutSides (fullCoordinateCuts r)) b (cutSides_nonempty_members _))
    simpa [Nat.mul_comm] using h
  · rw [←hmt]
    calc
      b*r = ∑ _ : Fin r,b := by simp [Nat.mul_comm]
      _ ≤ ∑ i,m i := Finset.sum_le_sum (fun i _=>hsingle i)

def repeatedRepresentation_pullback {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (f : WeakEmbedding G H) {b s : ℕ}
    (rep : RepeatedRepresentation H b s) : RepeatedRepresentation G b s :=
  ⟨fun j x y=>rep.orders j (f.val x) (f.val y),
    fun j=>by
      let _ : IsWellOrder W (rep.orders j) := rep.wellOrdered j
      refine {trichotomous:=?_,wf:=InvImage.wf f.val (rep.wellOrdered j).wf}
      intro x y hxy hyx
      rcases trichotomous_of (rep.orders j) (f.val x) (f.val y) with h|h|h
      · exact (hxy h).elim
      · exact f.property h
      · exact (hyx h).elim,
    fun {x y} h=>by
      have he : comparisonSide (fun j a b=>rep.orders j (f.val a) (f.val b)) x y=
          comparisonSide rep.orders (f.val x) (f.val y) := by
        ext j
        rw [comparisonSide_mem,comparisonSide_mem]
      rw [he]
      exact rep.compares (f.val.map_adj h)⟩

theorem D_b_mono {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (f : WeakEmbedding G H) (b : ℕ) :
    D_b G b≤D_b H b := by
  apply D_b_lower
  intro s rep
  exact D_b_le (repeatedRepresentation_pullback f rep)

def productTiedOrder {r : ℕ} {α : Ordinal.{u}} (i : Fin r)
    (x y : ProductVertex r α) : Prop :=
  x i<y i ∨ (x i=y i ∧ WellOrderingRel x y)

theorem productTiedOrder_well {r : ℕ} {α : Ordinal.{u}} (i : Fin r) :
    IsWellOrder (ProductVertex r α) (productTiedOrder i) := by
  refine {trichotomous:=?_,wf:=?_}
  · intro x y hxy hyx
    rcases lt_trichotomy (x i) (y i) with h|h|h
    · exact (hxy (Or.inl h)).elim
    · rcases trichotomous_of WellOrderingRel x y with hf|he|hb
      · exact (hxy (Or.inr ⟨h,hf⟩)).elim
      · exact he
      · exact (hyx (Or.inr ⟨h.symm,hb⟩)).elim
    · exact (hyx (Or.inl h)).elim
  · let f (x : ProductVertex r α) := (x i,x)
    have hwf : WellFounded (Prod.Lex ((·<·) : Set.Iio α→Set.Iio α→Prop)
        (WellOrderingRel (α:=ProductVertex r α))) :=
      WellFounded.prod_lex wellFounded_lt IsWellOrder.wf
    exact (InvImage.wf f hwf).mono (fun _ _ h=>Prod.lex_def.mpr h)

theorem ordinalProduct_D_b {r : ℕ} {α : Ordinal.{u}} (hr : 2≤r)
    (hα : Ordinal.omega0≤α) (b : ℕ) : D_b (ordinalProductGraph r α) b=(b*r:ℕ) := by
  classical
  apply le_antisymm
  · let m : Fin r→ℕ := fun _=>b
    obtain ⟨φ,hφ⟩ := multiplicity_realized m
    let rep : RepeatedRepresentation (ordinalProductGraph r α) b (∑ i,m i) :=
      ⟨fun j=>productTiedOrder (φ j),fun j=>productTiedOrder_well (φ j),?_⟩
    · have h := D_b_le rep
      simpa [m,Nat.mul_comm] using h
    · intro x y ha
      obtain ⟨i,j,hxy,_⟩ := ha
      have hs : (Finset.univ.filter (fun j=>φ j=i))⊆
          comparisonSide (fun j=>productTiedOrder (φ j)) x y := by
        intro k hk
        have he := (Finset.mem_filter.mp hk).2
        exact (comparisonSide_mem _ _ _ _).mpr (Or.inl (he.symm ▸ hxy))
      exact (hφ i).symm.trans_le (Finset.card_le_card hs)
  · have h := D_b_mono (separatedCutNat_weakEmbedding_product (by omega : 1≤r) hα (fullCoordinateCuts r)) b
    rw [separatedCutGraph_D_b, tau_b_fullCuts hr] at h
    exact h

theorem repeated_cut_maximum_with_edge {r : ℕ} (hr : 1≤r) (A : CutFamily r)
    (hA : A.Nonempty) (b : ℕ) :
    (∀ {V : Type u} (G : SimpleGraph V), InCutClass G A →
      G.edgeSet.Nonempty → D_b G b≤(tau_b (cutSides A) b:ℕ∞)) ∧
    InCutClass (separatedCutGraph (X:=ℕ) hr A) A ∧
    (separatedCutGraph (X:=ℕ) hr A).edgeSet.Nonempty ∧
    D_b (separatedCutGraph (X:=ℕ) hr A) b=(tau_b (cutSides A) b:ℕ∞) :=
  ⟨fun _ h _=>D_b_le_tau h b,separatedCutGraph_inCutClass hr A,
    separatedCutGraph_has_edge hr A hA,separatedCutGraph_D_b hr A b⟩

/-- The first old coordinate is outside the new singleton anchor. -/
theorem anchorCut_zero_not_mem_last {n : ℕ} (hn : 0<n) :
    (Fin.castSucc (⟨0,hn⟩ : Fin n)) ∉ ({Fin.last n} : Finset (Fin (n+1))) := by
  simp; omega

/-- Adjoin a single last coordinate, forcing that coordinate and every
old hyperedge. All comparisons are on real cuts, with duplicates
automatically removed by the finite family. -/
def anchorCut {n : ℕ} (hn : 0<n) : CoordinateCut (n+1) :=
  coordinateCutOfSide {Fin.last n} (by simp)
    ⟨Fin.castSucc ⟨0,hn⟩,Finset.mem_compl.mpr (anchorCut_zero_not_mem_last hn)⟩

def anchorMemberCut {n : ℕ} (E : Finset (Fin n)) (hE : E.Nonempty) :
    CoordinateCut (n+1) :=
  coordinateCutOfSide (E.map Fin.castSuccEmb) hE.map
    ⟨Fin.last n,by
      apply Finset.mem_compl.mpr
      rintro hm
      obtain ⟨i,_,he⟩ := Finset.mem_map.mp hm
      exact Fin.castSucc_ne_last i he⟩

def anchorCutFamily {n : ℕ} (H : Finset (Finset (Fin n))) (hn : 0<n)
    (hH : ∀ E∈H,E.Nonempty) : CutFamily (n+1) :=
  insert (anchorCut hn) (H.attach.image (fun E=>anchorMemberCut E.val (hH E.val E.property)))

theorem anchorCutFamily_nonempty {n : ℕ} (H : Finset (Finset (Fin n))) (hn : 0<n)
    (hH : ∀ E∈H,E.Nonempty) : (anchorCutFamily H hn hH).Nonempty :=
  ⟨anchorCut hn,Finset.mem_insert_self _ _⟩

theorem anchor_cover_iff {n : ℕ} (H : Finset (Finset (Fin n))) (hn : 0<n)
    (hNE : H.Nonempty) (hH : ∀ E∈H,E.Nonempty) (b : ℕ) (m : Fin (n+1)→ℕ) :
    IntegralCover (cutSides (anchorCutFamily H hn hH)) b m ↔
      b≤m (Fin.last n) ∧ IntegralCover H b (fun i=>m i.castSucc) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · have hm : ({Fin.last n}:Finset (Fin (n+1)))∈cutSides (anchorCutFamily H hn hH) :=
        (cutSides_mem _ _).mpr ⟨anchorCut hn,Finset.mem_insert_self _ _,Finset.mem_insert_self _ _⟩
      simpa using h _ hm
    · intro E hE
      let D := anchorMemberCut E (hH E hE)
      have hD : D∈anchorCutFamily H hn hH := by
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨⟨E,hE⟩,Finset.mem_attach _ _,rfl⟩
      have hm : E.map Fin.castSuccEmb∈cutSides (anchorCutFamily H hn hH) :=
        (cutSides_mem _ _).mpr ⟨D,hD,Finset.mem_insert_self _ _⟩
      have hh := h _ hm
      rw [Finset.sum_map] at hh
      exact hh
  · rintro ⟨ha,hc⟩ S hS
    obtain ⟨D,hD,hSD⟩ := (cutSides_mem _ _).mp hS
    have hD' := Finset.mem_insert.mp hD
    rcases hD' with hD' | hD'
    · subst D
      change S∈({{Fin.last n},({Fin.last n}:Finset (Fin (n+1)))ᶜ}:Finset (Finset (Fin (n+1)))) at hSD
      rcases Finset.mem_insert.mp hSD with h|h
      · subst S;simpa using ha
      · have hS' := Finset.mem_singleton.mp h
        obtain ⟨E,hE⟩ := hNE
        have hu : E.map Fin.castSuccEmb⊆S := by
          rw [hS']
          intro j hj
          obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
          simp [Fin.castSucc_ne_last]
        exact (by rw [Finset.sum_map]; exact hc E hE : b≤∑ i∈E.map Fin.castSuccEmb,m i).trans
          (Finset.sum_le_sum_of_subset hu)
    · obtain ⟨E,_,rfl⟩ := Finset.mem_image.mp hD'
      change S∈({E.val.map Fin.castSuccEmb,(E.val.map Fin.castSuccEmb)ᶜ}:Finset (Finset (Fin (n+1)))) at hSD
      rcases Finset.mem_insert.mp hSD with he | he
      · rw [he,Finset.sum_map]
        exact hc E.val E.property
      · have hl : Fin.last n∈S := by
          rw [Finset.mem_singleton.mp he]
          apply Finset.mem_compl.mpr
          rintro h
          obtain ⟨i,_,h⟩ := Finset.mem_map.mp h
          exact Fin.castSucc_ne_last i h
        exact ha.trans (Finset.single_le_sum (fun _ _=>Nat.zero_le _) hl)

theorem tau_b_anchor {n : ℕ} (H : Finset (Finset (Fin n))) (hn : 0<n)
    (hNE : H.Nonempty) (hH : ∀ E∈H,E.Nonempty) (b : ℕ) :
    tau_b (cutSides (anchorCutFamily H hn hH)) b=b+tau_b H b := by
  classical
  obtain ⟨m,hm,ht⟩ := tau_b_attained H b hH
  let w : Fin (n+1)→ℕ := Fin.lastCases b m
  have hw : IntegralCover (cutSides (anchorCutFamily H hn hH)) b w := by
    refine (anchor_cover_iff H hn hNE hH b w).mpr ⟨?_,?_⟩
    · simp [w]
    · simpa [w] using hm
  apply le_antisymm
  · have h := tau_b_le hw
    rw [Fin.sum_univ_castSucc] at h
    simpa [w,ht,Nat.add_comm] using h
  · obtain ⟨z,hz,hzt⟩ := tau_b_attained (cutSides (anchorCutFamily H hn hH)) b (cutSides_nonempty_members _)
    obtain ⟨ha,hc⟩ := (anchor_cover_iff H hn hNE hH b z).mp hz
    have hl := tau_b_le hc
    rw [←hzt,Fin.sum_univ_castSucc]
    omega

/-- Positivity proof field for the anchored graph dimension. -/
theorem anchor_graph_D_b_positive_coordinates {n : ℕ} (_hn : 0<n) :
    1≤n+1 := by
  omega

theorem anchor_graph_D_b {n : ℕ} (H : Finset (Finset (Fin n))) (hn : 0<n)
    (hNE : H.Nonempty) (hH : ∀ E∈H,E.Nonempty) (b : ℕ) :
    D_b (separatedCutGraph (X:=ℕ) (anchor_graph_D_b_positive_coordinates hn) (anchorCutFamily H hn hH)) b =
      (b+tau_b H b:ℕ) := by
  rw [separatedCutGraph_D_b,tau_b_anchor H hn hNE hH b]

/-- Deleting at most b−1 orders cannot erase either directed
comparison; the flipped ordered endpoints give the reverse direction. -/
theorem repeated_comparison_iff_deletion {V : Type u} (G : SimpleGraph V)
    {b s : ℕ} (hb : 1≤b) (orders : Fin s→V→V→Prop) :
    (∀ {x y},G.Adj x y → b≤(comparisonSide orders x y).card) ↔
      ∀ {x y},G.Adj x y → ∀ deleted : Finset (Fin s),deleted.card≤b-1 →
        (comparisonSide orders x y \ deleted).Nonempty := by
  constructor
  · intro h x y hxy deleted hd
    apply Finset.sdiff_nonempty.mpr
    intro hs
    have hle := Finset.card_le_card hs
    have hcount := h hxy
    omega
  · intro h x y hxy
    by_contra! hn
    have hbad := h hxy (comparisonSide orders x y) (by omega)
    simp at hbad

noncomputable def transversalNumber {V : Type u} (H : Finset (Finset V))
    [DecidableEq V] : ℕ :=
  sInf {t | ∃ S : Finset V,(∀ E∈H,(E∩S).Nonempty) ∧ S.card=t}

theorem tau_one_eq_transversal {V : Type u} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (hH : ∀ E∈H,E.Nonempty) :
    tau_b H 1=transversalNumber H := by
  classical
  have hTrans : {t : ℕ | ∃ S : Finset V,(∀ E∈H,(E∩S).Nonempty) ∧ S.card=t}.Nonempty := by
    refine ⟨_,Finset.univ,?_ ,rfl⟩
    intro E hE
    simpa using hH E hE
  obtain ⟨S,hS,hSt⟩ := Nat.sInf_mem hTrans
  obtain ⟨m,hm,hmt⟩ := tau_b_attained H 1 hH
  apply le_antisymm
  · let z (i : V) : ℕ := if i∈S then 1 else 0
    have hz : IntegralCover H 1 z := by
      intro E hE
      obtain ⟨i,hi⟩ := hS E hE
      obtain ⟨hiE,hiS⟩ := Finset.mem_inter.mp hi
      have hle := Finset.single_le_sum (f:=z) (fun j _=>Nat.zero_le _) hiE
      simpa [z,hiS] using hle
    have h := tau_b_le hz
    unfold z at h
    rw [Finset.sum_boole] at h
    simpa [transversalNumber,←hSt] using h
  · let T := Finset.univ.filter (fun i=>0<m i)
    have hT : ∀ E∈H,(E∩T).Nonempty := by
      intro E hE
      by_contra hn
      have hz : ∑ i∈E,m i=0 := Finset.sum_eq_zero (fun i hi=>by
        by_contra hne
        apply hn
        exact ⟨i,Finset.mem_inter.mpr ⟨hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero hne⟩⟩⟩)
      have h := hm E hE
      omega
    have ht : transversalNumber H≤T.card := Nat.sInf_le ⟨T,hT,rfl⟩
    have hcard : T.card≤∑ i,m i := by
      rw [Finset.card_eq_sum_ones]
      have hle : (∑ i∈T,(1:ℕ))≤∑ i∈T,m i := by
        apply Finset.sum_le_sum
        intro i hi
        exact (Finset.mem_filter.mp hi).2
      exact hle.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    exact ht.trans (hmt ▸ hcard)

theorem D_b_eq_top_iff {V : Type u} (G : SimpleGraph V) (b : ℕ) :
    D_b G b=⊤ ↔ ∀ s : ℕ, IsEmpty (RepeatedRepresentation G b s) := by
  constructor
  · intro h s
    refine ⟨fun rep=>?_⟩
    have he := D_b_le rep
    rw [h] at he
    exact (not_le_of_gt (ENat.natCast_lt_top s)) he
  · intro h
    apply top_unique
    apply D_b_lower
    intro s rep
    exact (h s).false rep |>.elim

theorem D_b_attained {V : Type u} (G : SimpleGraph V) (b : ℕ)
    (h : ∃ s,Nonempty (RepeatedRepresentation G b s)) :
    ∃ s, ∃ _rep : RepeatedRepresentation G b s, D_b G b=(s:ℕ∞) := by
  let S : Set ℕ := {s | Nonempty (RepeatedRepresentation G b s)}
  have hS : S.Nonempty := h
  obtain ⟨rep⟩ := Nat.sInf_mem hS
  refine ⟨sInf S,rep,le_antisymm (D_b_le rep) ?_⟩
  apply D_b_lower
  intro s q
  exact ENat.natCast_le_natCast.mpr (Nat.sInf_le (show s∈S from ⟨q⟩))

theorem D_b_eq_nat_iff {V : Type u} (G : SimpleGraph V) (b s : ℕ) :
    D_b G b=(s:ℕ∞) ↔ Nonempty (RepeatedRepresentation G b s) ∧
      ∀ t : ℕ,Nonempty (RepeatedRepresentation G b t) → s≤t := by
  constructor
  · intro h
    have h' : ∃ t,Nonempty (RepeatedRepresentation G b t) := by
      by_contra! he
      have ht := (D_b_eq_top_iff G b).mpr (fun t=>he t)
      exact (ne_of_lt (ENat.natCast_lt_top s)) (h.symm.trans ht)
    obtain ⟨t,rep,ht⟩ := D_b_attained G b h'
    have hts : t=s := ENat.natCast_inj.mp (ht.symm.trans h)
    subst t
    refine ⟨⟨rep⟩,?_⟩
    rintro k ⟨q⟩
    exact ENat.natCast_le_natCast.mp (h.symm ▸ D_b_le q)
  · rintro ⟨⟨rep⟩,h⟩
    apply le_antisymm (D_b_le rep)
    apply D_b_lower
    intro t q
    exact ENat.natCast_le_natCast.mpr (h t ⟨q⟩)

theorem one_comparison_iff {V : Type u} (G : SimpleGraph V) {s : ℕ}
    (orders : Fin s→V→V→Prop) :
    (∀ {x y},G.Adj x y → 1≤(comparisonSide orders x y).card) ↔
      ∀ {x y},G.Adj x y → ∃ i,orders i x y := by
  constructor
  · intro h x y hxy
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (h hxy)
    exact ⟨i,(comparisonSide_mem _ _ _ _).mp hi⟩
  · intro h x y hxy
    obtain ⟨i,hi⟩ := h hxy
    exact Finset.card_pos.mpr ⟨i,(comparisonSide_mem _ _ _ _).mpr hi⟩

end OrdinalGraphEmbeddings
