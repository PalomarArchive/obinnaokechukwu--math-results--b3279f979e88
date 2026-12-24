module
public import Patience.PrimitiveObserved
public import Patience.OrdersPaley

/-! # Centred sign columns from an actual available Hadamard order -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Primitive

/-- Drop the distinguished all-ones column, then choose any s of the
remaining columns.  We do not assume the supplied order has a special label. -/
public theorem last_centered_signs {h s : ℕ} (hh : Orders.Available h) (hs : s<h) :
    ∃ S : Fin h → Fin s → Bool,
      (signs S)ᵀ*(signs S)=(h:ℝ) • 1 ∧ (signs S)ᵀ*ones h s=0 := by
  cases h with
  | zero => omega
  | succ n =>
    classical
    obtain ⟨H,Hh,a,_,ha⟩ := hh
    let f (j : Fin s) := a.succAbove (Fin.castLE (by omega : s≤n) j)
    have hf : Function.Injective f :=
      Fin.succAbove_right_injective.comp (Fin.castLE_injective _)
    have hfa (j : Fin s) : f j≠a := Fin.succAbove_ne _ _
    let S (i : Fin (n+1)) (j : Fin s) := decide (H i (f j)=1)
    have hS (i j) : signs S i j=(H i (f j):ℝ) := by
      obtain hb|hb := Unitary.mem_iff_eq_one_or_eq_neg_one.mp (Hh.apply_mem i (f j)) <;>
        simp [signs,S,hb]
    have ho : Hᵀ*H=((n+1:ℕ):ℤ) • 1 := by simpa using Hh.conjTranspose_mul
    have hh' (i j : Fin (n+1)) :
        ∑ k,(H k i:ℝ)*(H k j:ℝ) = if i=j then ((n+1:ℕ):ℝ) else 0 := by
      have H0 := congrArg (fun M : Matrix _ _ ℤ => M i j) ho
      simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at H0
      by_cases h : i=j
      · simpa [h] using (show ∑ k,(H k i:ℝ)*(H k j:ℝ) = ((n+1:ℕ):ℝ) by exact_mod_cast (by simpa [h] using H0 : ∑ k,H k i*H k j=((n+1:ℕ):ℤ)))
      · simpa [h] using (show ∑ k,(H k i:ℝ)*(H k j:ℝ) = 0 by exact_mod_cast (by simpa [h] using H0 : ∑ k,H k i*H k j=0))
    refine ⟨S,?_,?_⟩
    · ext i j
      simp only [Matrix.mul_apply,Matrix.transpose_apply,hS,hh',hf.eq_iff,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
      split <;> simp
    · ext i j
      have H1 := hh' (f i) a
      simpa [Matrix.mul_apply,ones,hS,ha,hfa] using H1
end Patience.Primitive
