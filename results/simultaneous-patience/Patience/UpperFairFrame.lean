module
public import Patience.TourSolves
public import Patience.UpperFairCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unpinned shift equations at the middle cut -/
open Matrix Patience.Tour
open scoped Matrix BigOperators
namespace Patience.Fair
variable {I : Type*} [Fintype I] [DecidableEq I] {s r : ℕ}

public theorem frame_main_unit (G : Frame ℝ I s r) (b : ℝ) :
    IsUnit (G.main b 1) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨G.U*resolvent s b*G.V + G.E*G.L,?_⟩
  rw [Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc,G.main_mul_U,
    Matrix.mul_assoc G.U,(shift_resolvent_twoSided s b).1,Matrix.mul_one,
    ←Matrix.mul_assoc,G.main_mul_E,Matrix.mul_one,G.synth]

/-- Right inverse from a prescribed cut target, with arbitrary constants. -/
public theorem fair_forward (G : Frame ℝ I s r) (b : ℝ) (j : Fin s) (z : Fin r → ℝ) :
    G.main b 1 *ᵥ (G.U *ᵥ (resolvent s b).col j + G.E *ᵥ z) = G.U.col j + G.E *ᵥ z := by
  rw [show (resolvent s b).col j = (resolvent s b) *ᵥ Pi.single j 1 from (mulVec_single_one _ _).symm]
  rw [mulVec_add,mulVec_mulVec,G.main_mul_U,mulVec_mulVec,Matrix.mul_assoc,
    (shift_resolvent_twoSided s b).1,Matrix.mul_one,mulVec_single_one,mulVec_mulVec,G.main_mul_E,Matrix.mul_one]

/-- Physical transposed solution in dual coordinates, scaled so each
Hadamard direction has entries ±1 rather than ±1/r. -/
public theorem fair_backward (G : Frame ℝ I s r) (b t : ℝ) (j : Fin s) (z : Fin r → ℝ) :
    (t • ((resolvent s b).row j ᵥ* G.V + z ᵥ* G.L)) ᵥ* G.main b 1 =
      t • (G.V.row j + z ᵥ* G.L) := by
  rw [smul_vecMul,add_vecMul,vecMul_vecMul,G.V_mul_main,←vecMul_vecMul,vecMul_vecMul z G.L _,G.L_mul_main,Matrix.one_mul]
  have hr : (resolvent s b).row j ᵥ* (1-band s b 1)=(1 : Matrix (Fin s) (Fin s) ℝ).row j :=
    congrArg (fun C : Matrix (Fin s) (Fin s) ℝ => C.row j) (shift_resolvent_twoSided s b).2
  rw [hr]; have hj : (1 : Matrix (Fin s) (Fin s) ℝ).row j=Pi.single j 1 := by
    funext i; by_cases h : j=i <;> simp [row,Matrix.one_apply,h,Ne.symm]
  rw [hj,single_one_vecMul]

/-- Orthogonality of the two cut vectors follows from left index strictly
before right index and disjoint added group constants. -/
public theorem fair_cut (G : Frame ℝ I s r) (b t : ℝ) (l j : Fin s) (hlj : l<j)
    (z w : Fin r → ℝ) (hzw : z ⬝ᵥ w=0) :
    (t • (G.V.row l + z ᵥ* G.L)) ⬝ᵥ (G.U *ᵥ (resolvent s b).col j + G.E *ᵥ w)=0 := by
  rw [smul_dotProduct,add_dotProduct,dotProduct_add,dotProduct_add]
  have hV (A : Matrix I (Fin s) ℝ) (f : Fin s → ℝ) :
      G.V.row l ⬝ᵥ (A *ᵥ f)=(G.V*A).row l ⬝ᵥ f := by rw [dotProduct_mulVec]; rfl
  have hE : G.V.row l ⬝ᵥ (G.E *ᵥ w)=(G.V*G.E).row l ⬝ᵥ w := by rw [dotProduct_mulVec]; rfl
  rw [hV,G.vu,hE,G.ve,←dotProduct_mulVec,←dotProduct_mulVec,
    mulVec_mulVec,G.lu,zero_mulVec,dotProduct_zero,mulVec_mulVec,G.le,one_mulVec,hzw]
  have he : (1 : Matrix (Fin s) (Fin s) ℝ).row l ⬝ᵥ (resolvent s b).col j=0 := by
    change ((1 : Matrix (Fin s) (Fin s) ℝ) * resolvent s b) l j=0
    rw [Matrix.one_mul,resolvent_apply,ite_eq_right (by omega)]
  rw [he]; simp [row,dotProduct]

end Patience.Fair
