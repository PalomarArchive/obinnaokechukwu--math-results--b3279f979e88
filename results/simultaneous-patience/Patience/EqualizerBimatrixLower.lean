module
public import Patience.EqualizerBimatrixExtrema
public import Patience.EqualizerBimatrixCost
public import Patience.ExtremalRectangular
/-! # Exact lower transfer from the extremal full-support zero-sum game -/
open Matrix Set
open scoped BigOperators Matrix
namespace Patience.Bimatrix

private theorem mixed_relabel {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → ℝ) :
    IsMixed (p ∘ e) ↔ IsMixed p := by simp only [IsMixed,Function.comp_apply,e.sum_comp,e.surjective.forall]

public theorem nash_relabel {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (A B : Matrix β β ℝ)
    (x y : β → ℝ) : Nash (A.submatrix e e) (B.submatrix e e) (x ∘ e) (y ∘ e) ↔ Nash A B x y := by
  have hr (j : α) : ((x ∘ e) ᵥ* B.submatrix e e) j = (x ᵥ* B) (e j) :=
    e.sum_comp (fun i => x i*B i (e j))
  have hc (i : α) : (A.submatrix e e *ᵥ (y ∘ e)) i = (A *ᵥ y) (e i) :=
    e.sum_comp (fun j => A (e i) j*y j)
  simp only [Nash,best,mixed_relabel,hr,hc,Function.comp_apply,e.surjective.forall]

/-- Unique full binary games on ≥2 actions necessarily have interior value:
otherwise any pure strategy of one player would also be optimal. -/
public theorem interior_of_unique {ι : Type*} [Fintype ι] [Nontrivial ι] (G : Matrix ι ι ℝ)
    (hg : IsPayoffGrid 1 G) {x y : ι → ℝ} {v : ℝ} (h : SaddleAt G x y v)
    (hx : ∀ i,0<x i) (hy : ∀ i,0<y i)
    (hu : ∀ z w,SaddleAt G z w v → z=x ∧ w=y) : 0<v ∧ v<1 := by
  classical
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  let d : ι → ℝ := fun k => if k=i then 1 else 0
  have hd : IsMixed d := ⟨fun t => by simp [d]; split <;> norm_num,by simp [d]⟩
  have grid (k t : ι) : G k t∈Icc 0 1 := by
    obtain ⟨a,ha,hh⟩ := hg k t; rw [hh]; exact ⟨by positivity,by exact_mod_cast ha⟩
  constructor
  · by_contra! hv
    have hr : RowGuarantee G d v := fun t => by
      have he : (d ᵥ* G) t=G i t := by simp [d,vecMul,dotProduct,ite_mul]
      rw [he]; exact hv.trans (grid i t).1
    have eq := congrFun (hu d y ⟨hd,h.2.1,hr,h.2.2.2⟩).1 j
    have h0 : d j=0 := by simp [d,hij.symm];
    exact (hx j).ne' (eq.symm.trans h0)
  · by_contra! hv
    have hc : ColGuarantee G d v := fun t => by
      have he : (G *ᵥ d) t=G t i := by simp [d,mulVec,dotProduct,mul_ite]
      rw [he]; exact (grid t i).2.trans hv
    have eq := congrFun (hu x d ⟨h.1,hd,h.2.2.1,hc⟩).2 j
    have h0 : d j=0 := by simp [d,hij.symm]
    exact (hy j).ne' (eq.symm.trans h0)

public theorem U_le_extremum {n : ℕ} (hn : 2≤n) (u : Bool) :
    U 1 1 n ≤ extremum u (n+2) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (show 1<n by omega))
  obtain ⟨a,⟨x,y,v,h,hx,hy,hu⟩,he⟩ := U_attained (fullGrid_nonempty (n:=n) (by decide : 0<1)) 1
  let G := gridPayoff a
  have g := gridPayoff_isPayoffGrid a
  have huni := fun z w (hs : SaddleAt G z w v) => And.intro (hu z w v hs).1 (hu z w v hs).2.1
  obtain ⟨hv,hv'⟩ := interior_of_unique G g h hx hy huni
  obtain ⟨ga,gb,eqn,xp,yp,hcost⟩ := transfer_binary G g h hv hv' hx hy huni
  let e : Fin (n+2) ≃ Act (Fin n) := (Fintype.equivFinOfCardEq (by simp [Act])).symm
  let A := (rowPay G).submatrix e e
  let B := (colPay G).submatrix e e
  let z := rowStrat x v
  let w := colStrat y v
  have hnash : ∀ k l,Nash A B k l ↔ k=z ∘ e ∧ l=w ∘ e := by
    intro k l
    have h' := nash_relabel e (rowPay G) (colPay G) (k ∘ e.symm) (l ∘ e.symm)
    simp only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] at h'
    rw [h',eqn]
    simp [z,w,Function.comp_def,funext_iff,e.symm.surjective.forall]
  have hh := cost_le_extremum u A B (fun i j => ga (e i) (e j)) (fun i j => gb (e i) (e j))
    ⟨_,_,(hnash _ _).mpr ⟨rfl,rfl⟩⟩ (fun _ => ⟨⟨_,_,hnash,fun i => xp (e i),fun i => yp (e i)⟩,
      e.symm (.inr true),e.symm (.inr false),e.symm (.inr false),e.symm (.inr false),
      by simpa [A,B] using total_nonconstant G⟩)
  rw [unique_cost _ _ hnash,rankCost_comp_equiv,rankCost_comp_equiv] at hh
  rw [he,gameRankCost_unique x y v h (fun k l t hs => ⟨(hu k l t hs).1,(hu k l t hs).2.1⟩)]
  exact (min_le_min (hcost 0 Fintype.card_pos).1 (hcost 0 Fintype.card_pos).2).trans hh
end Patience.Bimatrix
