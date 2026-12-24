module
public import Patience.OrdersOracleLimits

/-! # The mixed-radix sign query with verified coefficient-circuit counts
The cost component tracks data gates used by the explicit ternary tests and
the one-bit tensor sign merge. It excludes address/control and the constant
size base-table lookup. This is not a machine runtime theorem. -/
@[expose] public section
namespace Patience.Orders.Query
open FieldSearch

def countedFactor : (f : Factor) → Fin (size f) → Fin (size f) → Bool × ℕ
  | .paley j,x,y => Gates.countedBit (2*j+1) (decodeWord _ x) (decodeWord _ y)
  | .two,x,y => (factorBit .two x y,0)
  | .thirtySix,x,y => (factorBit .thirtySix x y,0)

theorem countedFactor_correct (f : Factor) (i j : Fin (size f)) :
    (countedFactor f i j).1=factorBit f i j := by
  cases f with
  | two => rfl
  | thirtySix => rfl
  | paley u => exact (Gates.countedBit_spec _ _ _).1

def countedTensor : (fs : List Factor) → Fin (width fs) → Fin (width fs) → Bool × ℕ
  | [],_,_ => (true,0)
  | f::fs,i,j =>
    let u := finProdFinEquiv.symm i; let v := finProdFinEquiv.symm j
    let a := countedFactor f u.1 v.1; let b := countedTensor fs u.2 v.2
    (a.1==b.1,a.2+b.2+5)

theorem countedTensor_correct (fs : List Factor) (i j : Fin (width fs)) :
    (countedTensor fs i j).1=tensor fs i j := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [countedTensor,countedFactor_correct,tensor,ih]

theorem countedTensor_bound (fs : List Factor) (i j : Fin (width fs)) (K : ℕ)
    (h : ∀ f ∈ fs,∀ x y,(countedFactor f x y).2≤K) :
    (countedTensor fs i j).2≤fs.length*(K+5) := by
  induction fs with
  | nil => simp [countedTensor]
  | cons f fs ih =>
    have ha := h f List.mem_cons_self (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
    have hb := ih (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      (fun f hf => h f (List.mem_cons_of_mem _ hf))
    simp only [countedTensor,List.length_cons,Nat.succ_mul]; omega

def countedOracle (fs : List Factor) (i j : ℕ) :=
  if hi : i<width fs then if hj : j<width fs then countedTensor fs ⟨i,hi⟩ ⟨j,hj⟩ else (true,0)
  else (true,0)

theorem countedOracle_correct (fs : List Factor) (i j : ℕ) :
    (countedOracle fs i j).1=oracle fs i j := by
  by_cases hi : i<width fs <;> by_cases hj : j<width fs <;> simp [countedOracle,oracle,hi,hj,countedTensor_correct]

def gateMajorant (A R : ℕ) := Nat.log 2 R*(2000*(27*inputLength R^(A+1)+1)^7+5)

theorem countedOracle_budget (A R : ℕ) (hR : 0<R) (i j : ℕ) :
    (countedOracle (recipe A R) i j).2≤gateMajorant A R := by
  unfold countedOracle
  split
  · split
    · apply (countedTensor_bound _ _ _ (2000*(27*inputLength R^(A+1)+1)^7) ?_).trans
      · exact Nat.mul_le_mul_right _ (recipe_length A R hR)
      · intro f hf x y
        cases f with
        | two => exact Nat.zero_le _
        | thirtySix => exact Nat.zero_le _
        | paley u => exact field_gates_in_recipe A R hf _ _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

end Patience.Orders.Query
