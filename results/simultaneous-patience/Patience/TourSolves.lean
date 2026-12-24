module

public import Patience.TourGrid
public import Patience.TourFirst

/-! # The pinned forward and backward equations in tour coordinates -/
@[expose] public section
namespace Patience.Tour
open Matrix Finset
noncomputable section
namespace Frame
variable {I : Type*} [DecidableEq I] [Fintype I] {s r : ℕ}
variable (G : Frame ℝ I s r) (b : ℝ) (W : Matrix (Fin r) (Fin r) ℝ)
variable (F : Matrix (Fin r) I ℝ) (hF : F * G.E = 1)

theorem V_mul_main : G.V * G.main b W = (1-band s b 1)*G.V := by
  simp [main, Matrix.mul_add,Matrix.mul_sub,←Matrix.mul_assoc,G.vu,G.ve, Matrix.sub_mul]

theorem L_mul_main : G.L * G.main b W = W*G.L := by
  simp [main, Matrix.mul_add,Matrix.mul_sub,←Matrix.mul_assoc,G.lu,G.le, Matrix.sub_mul]

include hF
theorem F_expand : F = (F*G.U)*G.V + G.L := by
  calc
    F = F * (G.U*G.V + G.E*G.L) := by rw [G.synth, Matrix.mul_one]
    _ = _ := by rw [Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc,hF,Matrix.one_mul]

/-- The group shifts and the constant translation solve the two actual block equations. -/
theorem phys_forward (d : Fin s → ℝ) (z : Fin r → ℝ) :
    let a := resolvent s b *ᵥ d
    let u := G.U *ᵥ a
    let c := z - F *ᵥ u
    G.phys b W F *ᵥ Sum.elim (u + G.E *ᵥ c) (-(W *ᵥ c)) =
      Sum.elim (G.U *ᵥ d) z := by
  intro a u c
  rw [phys,fromBlocks_mulVec]
  change Sum.elim (G.main b W *ᵥ (u + G.E *ᵥ c) + G.E *ᵥ (-(W *ᵥ c)))
    (F *ᵥ (u + G.E *ᵥ c) + 0 *ᵥ (-(W *ᵥ c))) = _
  congr 1
  · have hu : G.main b W *ᵥ u = G.U *ᵥ d := by
      change G.main b W *ᵥ (G.U *ᵥ (resolvent s b *ᵥ d)) = _
      rw [mulVec_mulVec,G.main_mul_U,mulVec_mulVec,Matrix.mul_assoc,
        (shift_resolvent_twoSided s b).1,Matrix.mul_one]
    rw [mulVec_add,hu,mulVec_neg,mulVec_mulVec,G.main_mul_E,mulVec_mulVec,add_neg_cancel_right]
  · simp [mulVec_add, mulVec_mulVec,hF,c]

/-- The transpose equation takes a prescribed group sum p. Its actual pin
solution is e − Wᵀp and the remaining directions use the transposed resolvent. -/
theorem phys_backward (e p : Fin r → ℝ) :
    let v := e - Wᵀ *ᵥ p
    let a := -((resolvent s b)ᵀ *ᵥ (F*G.U)ᵀ *ᵥ v)
    (G.phys b W F)ᵀ *ᵥ Sum.elim (G.Vᵀ *ᵥ a + G.Lᵀ *ᵥ p) v =
      Sum.elim (G.Lᵀ *ᵥ e) p := by
  intro v a
  have h1 := congrArg Matrix.transpose (G.V_mul_main b W)
  have h2 := congrArg Matrix.transpose (G.L_mul_main b W)
  have hf := congrArg Matrix.transpose (G.F_expand F hF)
  have h3 := congrArg Matrix.transpose G.ve
  have h4 := congrArg Matrix.transpose G.le
  have hR := congrArg Matrix.transpose (shift_resolvent_twoSided s b).2
  simp only [transpose_mul,transpose_add,transpose_zero,transpose_one] at h1 h2 hf h3 h4 hR
  rw [phys,fromBlocks_transpose,fromBlocks_mulVec]
  change Sum.elim ((G.main b W)ᵀ *ᵥ (G.Vᵀ *ᵥ a + G.Lᵀ *ᵥ p) + Fᵀ *ᵥ v)
    (G.Eᵀ *ᵥ (G.Vᵀ *ᵥ a + G.Lᵀ *ᵥ p) + (0 : Matrix _ _ ℝ)ᵀ *ᵥ v) = _
  congr 1
  · rw [mulVec_add,mulVec_mulVec,h1,mulVec_mulVec,h2,←mulVec_mulVec,←mulVec_mulVec,hf,add_mulVec,
      ←mulVec_mulVec]
    have ha : (1-band s b 1)ᵀ *ᵥ a = -((F*G.U)ᵀ *ᵥ v) := by
      dsimp only [a]
      rw [mulVec_neg,mulVec_mulVec,hR,one_mulVec]
    rw [ha,mulVec_neg]
    have hv : G.Lᵀ *ᵥ v = G.Lᵀ *ᵥ e - G.Lᵀ *ᵥ (Wᵀ *ᵥ p) := mulVec_sub _ _ _
    rw [hv,transpose_mul]; abel
  · simp [mulVec_add,mulVec_mulVec,h3,h4]

end Frame
end
end Patience.Tour
