module
public import Patience.UpperFairPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixing vertices with integer weights restores uniform absorption -/
open Matrix Set
open scoped Matrix BigOperators
namespace Patience.Fair

/-- A fair row may need *several* vertices for positive absorption.
Take one maximizing absorption in each opposing column, average their
integer numerators, and pair the result with the opponent at the largest
individual denominator. This incurs only one extra factor N. -/
public theorem exists_absorbing_pair {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (q : ℝ) (hq : 1 ≤ q) (hM : ∀ i j, |(M i j : ℝ)| ≤ q)
    (L : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hL : ∀ i j,0≤L i j)
    (x₀ y₀ : Fin (n+1) → ℝ) (hx₀ : x₀ ∈ rowFace (M.map (fun z : ℤ => (z:ℝ))))
    (ha₀ : ∀ j,0 < (x₀ ᵥ* L) j) (hy₀ : IsMixed y₀) (hc₀ : ColGuarantee (M.map (fun z : ℤ => (z:ℝ))) y₀ 0) :
    ∃ x y dx dy, x ∈ rowFace (M.map (fun z : ℤ => (z:ℝ))) ∧ (∀ j,0<(x ᵥ* L) j) ∧
      IsMixed y ∧ ColGuarantee (M.map (fun z : ℤ => (z:ℝ))) y 0 ∧
      0<dx ∧ 0<dy ∧ dx ∈ clearing x ∧ dy ∈ clearing y ∧
      (dx:ℝ)*(dy:ℝ) ≤ ((n:ℝ)+1)^3*(q*Real.sqrt n)^n := by
  classical
  let A := M.map (fun z : ℤ => (z:ℝ))
  have hchoose (j : Fin (n+1)) : ∃ v ∈ rowFace A, 0 < (v ᵥ* L) j ∧ MidExtreme (rowFace A) v := by
    obtain ⟨v,hv,hm,he⟩ := exists_extreme_max (rowFace A) (isCompact_rowFace A) ⟨x₀,hx₀⟩ (L.col j)
    exact ⟨v,hv,(ha₀ j).trans_le (hm _ hx₀),he⟩
  choose v hv ha he using hchoose
  choose w d h hw hcw hd hh hcD hcH hbd using fun j => vertex_opponent M q hq hM (v j) (hv j) (he j) y₀ hy₀ hc₀
  obtain ⟨j₀,hmax⟩ := Finite.exists_max d
  let D := ∑ j,d j
  have hD : 0<D := Finset.sum_pos (fun j _ => hd j) Finset.univ_nonempty
  have hDr : (0:ℝ)<D := by exact_mod_cast hD
  let m (i) := ∑ j,(d j:ℝ)*v j i
  let x := ((D:ℝ)⁻¹) • m
  have hm0 (i) : 0 ≤ m i := Finset.sum_nonneg (fun j _ => mul_nonneg (by exact_mod_cast (hd j).le) ((hv j).1.1 i))
  have hMt : ∑ i,m i=(D:ℝ) := by
    simp only [m,Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => (d j:ℝ)*v j i),
      ←Finset.mul_sum,fun j => (hv j).1.2,mul_one,D,Int.cast_sum]
  have hxm : IsMixed x := ⟨fun i => mul_nonneg (inv_nonneg.mpr hDr.le) (hm0 i),by
    change ∑ i,(D:ℝ)⁻¹*m i=1; rw [←Finset.mul_sum,hMt,inv_mul_cancel₀ hDr.ne']⟩
  have heval (G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (l : Fin (n+1)) :
      (x ᵥ* G) l=(D:ℝ)⁻¹*(∑ j,(d j:ℝ)*(v j ᵥ* G) l) := by
    simp only [x,smul_vecMul,Pi.smul_apply,smul_eq_mul]
    congr 1
    simp only [vecMul,dotProduct,m,Finset.sum_mul,mul_assoc,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hrow : x ∈ rowFace A := ⟨hxm,fun j => by
    rw [heval]; exact mul_nonneg (inv_nonneg.mpr hDr.le) (Finset.sum_nonneg
      (fun l _ => mul_nonneg (by exact_mod_cast (hd l).le) ((hv l).2 j)))⟩
  have habs (j : Fin (n+1)) : 0 < (x ᵥ* L) j := by
    rw [heval]; apply mul_pos (inv_pos.mpr hDr)
    apply lt_of_lt_of_le (mul_pos (by exact_mod_cast hd j : (0:ℝ)<d j) (ha j))
    apply Finset.single_le_sum (f := fun l => (d l:ℝ)*(v l ᵥ* L) j) _ (Finset.mem_univ j)
    intro l _; apply mul_nonneg (show (0:ℝ) ≤ d l by exact_mod_cast (hd l).le)
    change 0 ≤ ∑ i,v l i*L i j
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((hv l).1.1 i) (hL i j)
  have hclear : D ∈ clearing x := by
    intro i
    choose a hA using fun j => (hcD j : d j ∈ clearing (v j)) i
    refine ⟨∑ j,a j,?_⟩
    change (D:ℝ)*((D:ℝ)⁻¹*m i) = _
    rw [← mul_assoc,mul_inv_cancel₀ hDr.ne',one_mul,Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => hA j
  have hdM : D ≤ ((n:ℤ)+1)*d j₀ := by
    calc D ≤ ∑ _ : Fin (n+1),d j₀ := Finset.sum_le_sum fun j _ => hmax j
         _ = _ := by simp
  refine ⟨x,w j₀,D,h j₀,hrow,habs,hw j₀,hcw j₀,hD,hh j₀,hclear,hcH j₀,?_⟩
  calc
    (D:ℝ)*(h j₀:ℝ) ≤ (((n:ℝ)+1)*(d j₀:ℝ))*(h j₀:ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hdM) (by exact_mod_cast (hh j₀).le)
    _ ≤ _ := by
      rw [mul_assoc]
      calc
        _ ≤ ((n:ℝ)+1)*(((n:ℝ)+1)^2*(q*Real.sqrt n)^n) :=
          mul_le_mul_of_nonneg_left (hbd j₀) (by positivity)
        _ = _ := by ring

end Patience.Fair
