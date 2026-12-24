module
public import Patience.UpperFairBorder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Flipping the two kernels independently -/
open Matrix Set
open scoped Matrix BigOperators
namespace Patience.Fair
variable {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}

@[expose] public noncomputable def orient (r : ℝ) : ℤ := if 0≤r then 1 else -1

@[simp] public theorem abs_orient (r : ℝ) : |orient r| = 1 := by unfold orient; split <;> simp

public theorem undo_flip (a z t : ℝ) (h : z * (orient a : ℝ)=t*a) : z=t*|a| := by
  by_cases ha : 0≤a
  · simpa [orient,ha,abs_of_nonneg ha] using h
  · simp [orient,ha,abs_of_neg (lt_of_not_ge ha)] at h ⊢; linarith

public theorem abs_mul_orient (a : ℝ) : |a| * (orient a : ℝ)=a := by
  by_cases ha : 0≤a
  · simp [orient,ha,abs_of_nonneg ha]
  · simp [orient,ha,abs_of_neg (lt_of_not_ge ha)]

/-- Border and flip a concrete core. The weights are precisely the absolute
values of the two null vectors, with the last coordinate one on each side. -/
@[expose] public noncomputable def splitWitness [Nonempty α] (S : SplitCore α q) (hq : 0<q) :
    SignedWitness (α ⊕ Unit) q := by
  classical
  let X := Sum.elim S.x (fun _ : Unit => (1:ℝ))
  let Y := Sum.elim S.y (fun _ : Unit => (1:ℝ))
  choose B hB hb using bordered_grid S hq
  let M : Matrix (α ⊕ Unit) (α ⊕ Unit) ℤ := of fun i j => orient (X i)*B i j*orient (Y j)
  let P := M.map (fun z : ℤ => (z:ℝ))
  have hP (i j) : P i j=(orient (X i):ℝ)*bordered S i j*(orient (Y j):ℝ) := by
    simp [P,M,hB]
  have hr (v : α ⊕ Unit → ℝ) (i) : (P *ᵥ v) i =
      (orient (X i):ℝ)*(bordered S *ᵥ (fun j => v j*(orient (Y j):ℝ))) i := by
    simp only [mulVec,dotProduct,hP,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have hl (u : α ⊕ Unit → ℝ) (j) : (u ᵥ* P) j =
      ((fun i => u i*(orient (X i):ℝ)) ᵥ* bordered S) j * (orient (Y j):ℝ) := by
    simp only [vecMul,dotProduct,hP,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  have hon (t : ℝ) : (orient t : ℝ) ≠ 0 := by unfold orient; split <;> norm_num
  have HX (i) : X i≠0 := by cases i <;> first | exact S.xnz _ | exact one_ne_zero
  have HY (i) : Y i≠0 := by cases i <;> first | exact S.ynz _ | exact one_ne_zero
  have rk (v : α ⊕ Unit → ℝ) (hv : P *ᵥ v=0) : ∃ t : ℝ,v=t • (fun j => |Y j|) := by
    let w (j : α ⊕ Unit) := v j*(orient (Y j):ℝ)
    have hw : bordered S *ᵥ w=0 := by
      funext i
      exact (mul_eq_zero.mp ((hr v i).symm.trans (congrFun hv i))).resolve_left (hon _)
    have hw' := bordered_rker S w hw
    exact ⟨w (.inr ()),funext fun j => undo_flip _ _ _ (congrFun hw' j)⟩
  refine { M := M, bounded := fun i j => by simp [M,abs_mul,hb i j],
           left := fun i => |X i|, right := fun j => |Y j|,
           lpos := fun i => abs_pos.mpr (HX i), rpos := fun i => abs_pos.mpr (HY i),
           lunit := ⟨.inr (),by simp [X]⟩, runit := ⟨.inr (),by simp [Y]⟩,
           lnull := ?_, rnull := ?_, lker := ?_, rker := rk, active := ?_ }
  · funext j; change ((fun i => |X i|) ᵥ* P) j=0; rw [hl]
    simp only [abs_mul_orient]; rw [show (fun i => X i) ᵥ* bordered S=0 from bordered_left S]; simp
  · funext i; change (P *ᵥ (fun j => |Y j|)) i=0; rw [hr]
    simp only [abs_mul_orient]; rw [show bordered S *ᵥ (fun j => Y j)=0 from bordered_right S]; simp
  · intro u hu; let w (i : α ⊕ Unit) := u i*(orient (X i):ℝ)
    have hw : w ᵥ* bordered S=0 := by
      funext j; exact (mul_eq_zero.mp ((hl u j).symm.trans (congrFun hu j))).resolve_right (hon _)
    have hw' := bordered_lker S w hw
    exact ⟨w (.inr ()),funext fun i => undo_flip _ _ _ (congrFun hw' i)⟩
  · intro j; by_contra! h
    have hz : P *ᵥ Pi.single j (1:ℝ)=0 := by ext i; simp [P,h]
    obtain ⟨t,ht⟩ := rk _ hz
    obtain ⟨i,hi⟩ := exists_ne j
    have hti := congrFun ht i
    have ht0 : t=0 := (mul_eq_zero.mp (show t*|Y i|=0 by simpa [hi,Ne.symm hi] using hti.symm)).resolve_right (abs_ne_zero.mpr (HY i))
    have htj := congrFun ht j; simp [ht0] at htj

@[simp] public theorem splitWitness_left [Nonempty α] (S : SplitCore α q) (hq) (i) :
    (splitWitness S hq).left i = |Sum.elim S.x (fun _ : Unit => 1) i| := rfl
@[simp] public theorem splitWitness_right [Nonempty α] (S : SplitCore α q) (hq) (j) :
    (splitWitness S hq).right j = |Sum.elim S.y (fun _ : Unit => 1) j| := rfl

end Patience.Fair
