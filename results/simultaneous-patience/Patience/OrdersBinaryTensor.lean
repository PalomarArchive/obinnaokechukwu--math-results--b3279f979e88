module
public import Patience.OrdersBinaryDivide

/-! # Charge actual mixed-radix divisions in the physical sign query
Every factor address is obtained by two runs of the proved binary
long-division circuit. The fixed operand width is the bit length of the cap.
Field coefficient data gates use the previously validated charged evaluator. -/
@[expose] public section
namespace Patience.Orders.Query
open Binary

def factorAt (f : Factor) (i j : ℕ) : Bool × ℕ :=
  if hi : i<size f then if hj : j<size f then countedFactor f ⟨i,hi⟩ ⟨j,hj⟩ else (true,0) else (true,0)

def binaryTensor (w : ℕ) : List Factor → ℕ → ℕ → Bool × ℕ
  | [],_,_ => (true,0)
  | f::fs,i,j =>
    let u := pairAddress w i (width fs); let v := pairAddress w j (width fs)
    let a := factorAt f u.1.1 v.1.1; let b := binaryTensor w fs u.1.2 v.1.2
    (a.1==b.1,u.2+v.2+a.2+b.2+5)

theorem binaryTensor_spec (w : ℕ) (fs : List Factor) (i j : Fin (width fs)) (hw : width fs<2^w) :
    binaryTensor w fs i j=((countedTensor fs i j).1,
      (countedTensor fs i j).2 + fs.length*(2*(w*(17*(w+1)+1)))) := by
  induction fs with
  | nil => simp [binaryTensor,countedTensor]
  | cons f fs ih =>
    let e := (finProdFinEquiv (m:=size f) (n:=width fs)).symm
    have hd : width fs<2^w := (Nat.le_mul_of_pos_left _ (size_pos f)).trans_lt hw
    have hi := pairAddress_spec (i.isLt.trans hw) (width_pos fs) hd
    have hj := pairAddress_spec (j.isLt.trans hw) (width_pos fs) hd
    have qi : i.val/width fs=(e i).1.val := rfl
    have qj : j.val/width fs=(e j).1.val := rfl
    have ri : i.val%width fs=(e i).2.val := rfl
    have rj : j.val%width fs=(e j).2.val := rfl
    rw [binaryTensor,hi,hj]
    simp only [qi,qj,ri,rj,factorAt,(e i).1.isLt,(e j).1.isLt,dite_true,ih _ _ hd]
    change ( _,_ ) = (_, _)
    congr 1
    change _ = ((countedFactor f (e i).1 (e j).1).2+(countedTensor fs (e i).2 (e j).2).2+5)+
      (fs.length+1)*(2*(w*(17*(w+1)+1)))
    ring

theorem selected_binary_budget (A R : ℕ) (hR : 0<R) (i j : Fin (width (recipe A R))) :
    (binaryTensor (inputLength R) (recipe A R) i j).1=oracle (recipe A R) i j ∧
    (binaryTensor (inputLength R) (recipe A R) i j).2≤
      gateMajorant A R+(Nat.log 2 R)*(2*(inputLength R*(17*(inputLength R+1)+1))) := by
  have hw := (recipe_fits A R hR).trans_lt (inputLength_bits hR).2
  rw [binaryTensor_spec _ _ _ _ hw]
  refine ⟨(countedTensor_correct _ _ _).trans (oracle_on _ _ _).symm,?_⟩
  have h := countedOracle_budget A R hR i j
  simp only [countedOracle,i.isLt,j.isLt,dite_true] at h
  exact Nat.add_le_add h (Nat.mul_le_mul_right _ (recipe_length A R hR))

end Patience.Orders.Query
