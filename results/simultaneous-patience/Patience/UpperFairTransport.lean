module
public import Patience.UpperFairFlip

/-! # Simultaneous lower bounds survive a bijective action renaming -/
open Matrix
open scoped Matrix BigOperators ENNReal
namespace Patience.Fair
variable {α β : Type*} [Fintype α] [Fintype β] {q : ℕ}

public theorem transported_left (e : α≃β) (A : Matrix α α ℝ) (x : β→ℝ) (i : α) :
    (x ᵥ* A.submatrix e.symm e.symm) (e i) = ((x ∘ e) ᵥ* A) i := by
  simp only [vecMul,dotProduct]
  rw [←e.sum_comp]
  simp

public theorem transported_right (e : α≃β) (A : Matrix α α ℝ) (x : β→ℝ) (i : α) :
    (A.submatrix e.symm e.symm *ᵥ x) (e i) = (A *ᵥ (x ∘ e)) i := by
  simp only [mulVec,dotProduct]
  rw [←e.sum_comp]
  simp

@[expose] public noncomputable def renameWitness (e : α≃β) (S : SignedWitness α q) :
    SignedWitness β q := by
  let A := S.M.map (fun a:ℤ => (a:ℝ))
  refine { M := S.M.submatrix e.symm e.symm, bounded := fun i j => S.bounded _ _
           left := S.left ∘ e.symm, right := S.right ∘ e.symm
           lpos := fun i => S.lpos _, rpos := fun i => S.rpos _
           lunit := ?_, runit := ?_, lnull := ?_, rnull := ?_, lker := ?_, rker := ?_, active := ?_ }
  · obtain ⟨i,h⟩ := S.lunit; exact ⟨e i,by simpa⟩
  · obtain ⟨i,h⟩ := S.runit; exact ⟨e i,by simpa⟩
  · funext j; obtain ⟨i,rfl⟩ := e.surjective j
    change ((S.left ∘ e.symm) ᵥ* A.submatrix e.symm e.symm) (e i)=0
    rw [transported_left]; simpa [Function.comp_assoc] using congrFun S.lnull i
  · funext i; obtain ⟨j,rfl⟩ := e.surjective i
    change (A.submatrix e.symm e.symm *ᵥ (S.right ∘ e.symm)) (e j)=0
    rw [transported_right]; simpa [Function.comp_assoc] using congrFun S.rnull j
  · intro x hx
    obtain ⟨t,ht⟩ := S.lker (x ∘ e) (funext fun i =>
      (transported_left e A x i).symm.trans (congrFun hx (e i)))
    exact ⟨t,funext fun j => by simpa using congrFun ht (e.symm j)⟩
  · intro x hx
    obtain ⟨t,ht⟩ := S.rker (x ∘ e) (funext fun i =>
      (transported_right e A x i).symm.trans (congrFun hx (e i)))
    exact ⟨t,funext fun j => by simpa using congrFun ht (e.symm j)⟩
  · intro j; obtain ⟨i,hi⟩ := S.active (e.symm j); exact ⟨e i,by simpa using hi⟩

/-- Any physical split core of order n−1 gives a genuine n-action game with
both simultaneous fair costs bounded below by both-sides' core mass. -/
public theorem core_lower_of_card [DecidableEq α] [Nonempty α] {n : ℕ} [NeZero n]
    (hq : 0<q) (S : SplitCore α q) (hn : Fintype.card α+1=n) (v : ℝ)
    (hx : v≤∑ i,|S.x i|) (hy : v≤∑ i,|S.y i|) :
    ENNReal.ofReal v ≤ F q n ∧ ENNReal.ofReal v ≤ R q n := by
  let e : α ⊕ Unit ≃ Fin n := Fintype.equivOfCardEq (by simpa using hn)
  let W := splitWitness S hq
  let T := renameWitness e W
  have h₁ : ∑ i,T.left i=∑ i,W.left i := e.symm.sum_comp W.left
  have h₂ : ∑ i,T.right i=∑ i,W.right i := e.symm.sum_comp W.right
  have hh : v≤min (∑ i,T.left i) (∑ i,T.right i) := by
    rw [h₁,h₂]; apply le_min
    · simpa [W,Fintype.sum_sum_type] using hx.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1))
    · simpa [W,Fintype.sum_sum_type] using hy.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1))
  exact ⟨(ENNReal.ofReal_le_ofReal hh).trans (witness_lower hq T).1,
         (ENNReal.ofReal_le_ofReal hh).trans (witness_lower hq T).2⟩
end Patience.Fair
