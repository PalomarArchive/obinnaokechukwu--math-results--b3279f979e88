module
public import Patience.EqualizerConversionGame
public import Patience.EqualizerTargets
public import Patience.DigitChainTotals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Casting the actual four-lane chain into the game frame -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Conversion
open Patience.DigitChain
variable {ι κ σ : Type*}
@[expose] public noncomputable def realMatrix (A : Matrix ι κ ℤ) : Matrix ι κ ℝ :=
  A.map (Int.castRingHom ℝ)
@[expose] public noncomputable def realVector (v : ι → ℤ) : ι → ℝ := fun i => (v i : ℝ)

public theorem real_mul [Fintype κ] (A : Matrix ι κ ℤ) (B : Matrix κ σ ℤ) :
    realMatrix (A*B) = realMatrix A * realMatrix B := by
  ext i j; simp [realMatrix,Matrix.mul_apply]

public theorem real_transpose (A : Matrix ι κ ℤ) : realMatrix Aᵀ = (realMatrix A)ᵀ := rfl

public theorem real_mulVec [Fintype κ] (A : Matrix ι κ ℤ) (v : κ → ℤ) :
    realVector (A *ᵥ v) = realMatrix A *ᵥ realVector v := by
  funext i; simp [realMatrix,realVector,mulVec,dotProduct]

public theorem real_one [DecidableEq ι] : realMatrix (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i=j <;> simp [realMatrix,Matrix.one_apply,h]

public theorem binary_grid (q : ℕ) (hq : 0 < q) (A : Matrix ι κ ℤ)
    (h : ∀ i j, A i j=0 ∨ A i j=1) : IsPayoffGrid q (realMatrix A) := by
  intro i j
  rcases h i j with hh|hh
  · exact ⟨0,Nat.zero_le _,by simp [realMatrix,hh]⟩
  · exact ⟨1,hq,by simp [realMatrix,hh]⟩

@[expose] public def mask (n : ℕ) (i : Idx n) : Bool := decide (eta n i=1)
@[expose] public noncomputable def scale (n : ℕ) (i : Idx n) : ℝ := (-2)^i.1.val

public theorem mask_cast (n : ℕ) : bitVec (mask n) = realVector (eta n) := by
  funext i
  rcases eta_binary n i with h|h <;> norm_num [bitVec,bitEntry,mask,h,realVector]

public theorem abs_scale {n : ℕ} (i : Idx n) : |scale n i|=2^i.1.val := by
  simp [scale,abs_pow]

public theorem chain_control (L : ℕ) :
    ChainControl (realMatrix (R (2*L+1))) (mask _) (scale _) ((target L : ℤ) : ℝ) := by
  have ht : (realMatrix (R (2*L+1)))ᵀ *ᵥ bitVec (mask _) =
      realVector ((R _)ᵀ *ᵥ eta _) := by rw [mask_cast,← real_transpose,← real_mulVec]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j; rw [abs_scale]; exact one_le_pow₀ (by norm_num)
  · intro j
    have he : bitEntry (mask _ j)=((eta _ j : ℤ) : ℝ) := congrFun (mask_cast _) j
    rw [he,abs_scale]; unfold scale
    exact_mod_cast even_mask_scale L j
  · intro j; rw [abs_scale]
    have hh := (R_row_abs_lt j).le
    rw [pow_succ, mul_comm (_^_) (2:ℤ)] at hh
    change (∑ i, |((R _ j i : ℤ) : ℝ)|) ≤ _
    exact_mod_cast hh
  · change (∑ j : Idx (2*L+1), ∑ i, |((R _ j i : ℤ) : ℝ)|) ≤ _
    exact_mod_cast R_total_abs L
  · intro j; rw [ht]; unfold realVector; exact_mod_cast realized_tail_min _ j
  · refine ⟨(Fin.last (2*L),(0,0)),?_⟩
    rw [ht]; unfold realVector
    rw [last_weight]; norm_num

end Patience.Conversion
