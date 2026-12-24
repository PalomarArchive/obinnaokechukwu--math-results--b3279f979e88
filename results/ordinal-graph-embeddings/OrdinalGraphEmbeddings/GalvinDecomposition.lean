module
public import OrdinalGraphEmbeddings.FullCutClass
import all OrdinalGraphEmbeddings.FiniteCuts
import all OrdinalGraphEmbeddings.FullCuts

/-! # Actual Galvin–Ramsey edge subgraph decomposition -/

public section
universe u
namespace OrdinalGraphEmbeddings

/-- Opposite strict comparisons among a selected finite list. -/
def ordersDisagree {V : Type u} {s : ℕ} (o : Fin s → V → V → Prop) (x y : V) : Prop :=
  ∃ i j, o i x y ∧ o j y x

theorem ordersDisagree_swap {V : Type u} {s : ℕ} (o : Fin s → V → V → Prop) (x y : V) :
    ordersDisagree o x y ↔ ordersDisagree o y x := by
  constructor <;> rintro ⟨i,j,hi,hj⟩ <;> exact ⟨j,i,hj,hi⟩

/-- The same well-orders represent any graph on which they disagree on every edge. -/
theorem fullClass_of_disagree {V : Type u} {s : ℕ} (H : SimpleGraph V)
    (o : Fin s → V → V → Prop) (hw : ∀ i, IsWellOrder V (o i))
    (h : ∀ {x y}, H.Adj x y → ordersDisagree o x y) :
    InCutClass H (fullCoordinateCuts s) := by
  classical
  refine ⟨⟨o,hw,?_⟩⟩
  intro x y he
  obtain ⟨i,j,hi,hj⟩ := h he
  let P := comparisonSide o x y
  have hc : comparisonSide o y x = Pᶜ := by
    ext k
    simp only [P, comparisonSide, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl]
    let _ : IsWellOrder V (o k) := hw k
    constructor
    · exact asymm_of (o k)
    · intro hn
      rcases trichotomous_of (o k) x y with hf | eq | hb
      · exact (hn hf).elim
      · exact (he.ne eq).elim
      · exact hb
  have hp : P.Nonempty := ⟨i, by simp [P,comparisonSide,hi]⟩
  have hpc : Pᶜ.Nonempty := hc ▸ ⟨j, by simp [comparisonSide,hj]⟩
  let D := coordinateCutOfSide P hp hpc
  refine ⟨D,mem_fullCoordinateCuts D,?_⟩
  change ({P,Pᶜ} : Finset (Finset (Fin s))) = {P,comparisonSide o y x}
  rw [hc]

/-- Literal red edge subgraph: disagreement in the first n orders. -/
def galvinRed {V : Type u} {n : ℕ} {H : SimpleGraph V}
    (rep : CutRepresentation H (fullCoordinateCuts (n+1))) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ ordersDisagree (fun i : Fin n => rep.orders i.castSucc) x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, (ordersDisagree_swap _ _ _).mp h.2⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩

/-- Literal blue edge subgraph: all remaining edges of the host. -/
def galvinBlue {V : Type u} {n : ℕ} {H : SimpleGraph V}
    (rep : CutRepresentation H (fullCoordinateCuts (n+1))) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ ¬ ordersDisagree (fun i : Fin n => rep.orders i.castSucc) x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 ((ordersDisagree_swap _ _ _).mpr h')⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩

theorem galvinRedBlue_partition {V : Type u} {n : ℕ} {H : SimpleGraph V}
    (rep : CutRepresentation H (fullCoordinateCuts (n+1))) :
    galvinRed rep ⊔ galvinBlue rep = H ∧ galvinRed rep ⊓ galvinBlue rep = ⊥ := by
  classical
  constructor <;> ext x y <;> simp [galvinRed,galvinBlue] <;> tauto

theorem galvinRed_fullClass {V : Type u} {n : ℕ} {H : SimpleGraph V}
    (rep : CutRepresentation H (fullCoordinateCuts (n+1))) :
    InCutClass (galvinRed rep) (fullCoordinateCuts n) :=
  fullClass_of_disagree _ (fun i => rep.orders i.castSucc)
    (fun i => rep.wellOrdered i.castSucc) (fun h => h.2)

/-- The blue graph really is represented by just the first and last orders. -/
theorem galvinBlue_firstLast {V : Type u} {n : ℕ} (hn : 0 < n) {H : SimpleGraph V}
    (rep : CutRepresentation H (fullCoordinateCuts (n+1))) :
    InCutClass (galvinBlue rep) (fullCoordinateCuts 2) := by
  classical
  let first : Fin n := ⟨0,hn⟩
  let select : Fin 2 → Fin (n+1) := fun k => if k = 0 then first.castSucc else Fin.last n
  apply fullClass_of_disagree _ (rep.orders ∘ select) (fun k => rep.wellOrdered (select k))
  intro x y he
  obtain ⟨D,_,hD⟩ := rep.realizes he.1
  obtain ⟨P,hP,hPc,hval⟩ := D.property
  have hp : (comparisonSide rep.orders x y).Nonempty := by
    have hm : comparisonSide rep.orders x y ∈ D.val := by rw [hD,comparisonCut]; simp
    rw [hval] at hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact h.symm ▸ hP
    · exact (Finset.mem_singleton.mp h).symm ▸ hPc
  have hq : (comparisonSide rep.orders y x).Nonempty := by
    have hm : comparisonSide rep.orders y x ∈ D.val := by rw [hD,comparisonCut]; simp
    rw [hval] at hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact h.symm ▸ hP
    · exact (Finset.mem_singleton.mp h).symm ▸ hPc
  let _ : IsWellOrder V (rep.orders first.castSucc) := rep.wellOrdered first.castSucc
  rcases trichotomous_of (rep.orders first.castSucc) x y with hf | eq | hb
  · obtain ⟨j,hj⟩ := hq
    have hj' : rep.orders j y x := by simpa [comparisonSide] using hj
    have hjlast : j = Fin.last n := by
      by_contra hne
      obtain ⟨k,rfl⟩ := Fin.eq_castSucc_of_ne_last hne
      exact he.2 ⟨first,k,hf,hj'⟩
    exact ⟨0,1,by simpa [select] using hf,by simpa [select,hjlast] using hj'⟩
  · exact (he.1.ne eq).elim
  · obtain ⟨i,hi⟩ := hp
    have hi' : rep.orders i x y := by simpa [comparisonSide] using hi
    have hilast : i = Fin.last n := by
      by_contra hne
      obtain ⟨k,rfl⟩ := Fin.eq_castSucc_of_ne_last hne
      exact he.2 ⟨k,first,hi',hb⟩
    exact ⟨1,0,by simpa [select,hilast] using hi',by simpa [select] using hb⟩

/-- A literal colour class under colouring every host edge by its cut. -/
noncomputable def galvinCutGraph {V : Type u} {r : ℕ} {H : SimpleGraph V}
    (rep : CutRepresentation H (fullCoordinateCuts r)) (D : CoordinateCut r) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ D.val = comparisonCut rep.orders x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.trans (comparisonCut_swap _ _ _).symm⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩

theorem galvinCutGraph_partition {V : Type u} {r : ℕ} {H : SimpleGraph V}
    (rep : CutRepresentation H (fullCoordinateCuts r)) {x y : V} :
    H.Adj x y ↔ ∃! D : CoordinateCut r, (galvinCutGraph rep D).Adj x y := by
  constructor
  · intro h
    obtain ⟨D,_,hD⟩ := rep.realizes h
    refine ⟨D,⟨h,hD⟩,?_⟩
    intro E he
    exact Subtype.ext (he.2.trans hD.symm)
  · rintro ⟨D,hD,_⟩
    exact hD.1

/-- The cut-colour class has a two-order representation obtained by keeping one
actual coordinate from either side of the cut. -/
theorem galvinCutGraph_twoOrders {V : Type u} {r : ℕ} {H : SimpleGraph V}
    (rep : CutRepresentation H (fullCoordinateCuts r)) (D : CoordinateCut r)
    (P : Finset (Fin r)) (hD : D.val = {P,Pᶜ}) (i j : Fin r) (hi : i ∈ P) (hj : j ∈ Pᶜ) :
    InCutClass (galvinCutGraph rep D) (fullCoordinateCuts 2) := by
  classical
  let select : Fin 2 → Fin r := fun k => if k = 0 then i else j
  apply fullClass_of_disagree _ (rep.orders ∘ select) (fun k => rep.wellOrdered (select k))
  intro x y he
  have hPair : ({comparisonSide rep.orders x y,comparisonSide rep.orders y x} :
        Finset (Finset (Fin r))) = {P,Pᶜ} := he.2.symm.trans hD
  have hx : comparisonSide rep.orders x y ∈ ({P,Pᶜ} : Finset (Finset (Fin r))) := by
    rw [← hPair]; simp
  have hy : comparisonSide rep.orders y x ∈ ({P,Pᶜ} : Finset (Finset (Fin r))) := by
    rw [← hPair]; simp
  have hne : comparisonSide rep.orders x y ≠ comparisonSide rep.orders y x := by
    intro h
    rw [h] at hPair
    have hmem : P ∈ ({P,Pᶜ} : Finset (Finset (Fin r))) := by simp
    have hmemc : Pᶜ ∈ ({P,Pᶜ} : Finset (Finset (Fin r))) := by simp
    rw [← hPair] at hmem hmemc
    simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _),Finset.mem_singleton] at hmem hmemc
    have hPc : P = Pᶜ := hmem.trans hmemc.symm
    exact (Finset.mem_compl.mp (hPc ▸ hi)) hi
  rcases Finset.mem_insert.mp hx with h | h
  · have hy' := (Finset.mem_insert.mp hy).resolve_left (fun h' => hne (h.trans h'.symm))
    have hiy : i ∈ comparisonSide rep.orders x y := h.symm ▸ hi
    have hjx : j ∈ comparisonSide rep.orders y x := (Finset.mem_singleton.mp hy').symm ▸ hj
    exact ⟨0,1,by simpa [select,comparisonSide] using hiy,by simpa [select,comparisonSide] using hjx⟩
  · have h' := Finset.mem_singleton.mp h
    have hy' := (Finset.mem_insert.mp hy).resolve_right (fun h'' => hne (h'.trans (Finset.mem_singleton.mp h'').symm))
    have hjy : j ∈ comparisonSide rep.orders x y := h'.symm ▸ hj
    have hix : i ∈ comparisonSide rep.orders y x := hy'.symm ▸ hi
    exact ⟨1,0,by simpa [select,comparisonSide] using hjy,by simpa [select,comparisonSide] using hix⟩

theorem galvinCutGraph_fullClass {V : Type u} {r : ℕ} {H : SimpleGraph V}
    (rep : CutRepresentation H (fullCoordinateCuts r)) (D : CoordinateCut r) :
    InCutClass (galvinCutGraph rep D) (fullCoordinateCuts 2) := by
  obtain ⟨P,hP,hPc,hD⟩ := D.property
  obtain ⟨i,hi⟩ := hP
  obtain ⟨j,hj⟩ := hPc
  exact galvinCutGraph_twoOrders rep D P hD i j hi hj

end OrdinalGraphEmbeddings
