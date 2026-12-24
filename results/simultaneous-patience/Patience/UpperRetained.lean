module
public import Patience.UpperBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting and applying the reduced system for each retained rank -/
open Matrix Set
open scoped Matrix BigOperators
namespace Patience.Upper

/-- Restrict the tight-payoff differences to any retained action set. If one
omitted action has positive mass, these restricted columns are independent. -/
public theorem tight_difference_injective {ι κ : Type*} [Fintype ι] [Fintype κ] {b : ℕ}
    (P : Matrix ι κ ℝ) (x : ι → ℝ) (v : ℝ) (hx : IsMixed x) (hg : RowGuarantee P x v)
    (hmax : ∀ y w, IsMixed y → RowGuarantee P y w → w ≤ v)
    (hext : ∀ u w, IsMixed u → RowGuarantee P u v → IsMixed w → RowGuarantee P w v →
      (∀ i, x i = (u i + w i)/2) → u = w)
    (e : Fin b ↪ ι) (hpos : ∀ i, 0 < x (e i)) (ho : ∃ i ∉ range e, 0 < x i)
    (j₀ : κ) :
    Function.Injective (Matrix.of fun (j : {k // (x ᵥ* P) k = v}) (i : Fin b) =>
      P (e i) j.val - P (e i) j₀).mulVec := by
  intro u w hw
  let z := u-w
  let a := extendByZero e z
  let m := ∑ i, a i
  let h : ι → ℝ := a - m • x
  let t := (a ᵥ* P) j₀ - m*v
  have hconst (j : κ) (hj : (x ᵥ* P) j = v) : (a ᵥ* P) j = (a ᵥ* P) j₀ := by
    rw [show a = extendByZero e z from rfl, extend_payoffs]
    have hh := congrFun hw (⟨j,hj⟩ : {k // (x ᵥ* P) k = v})
    change ∑ i, (P (e i) j - P (e i) j₀)*u i = ∑ i, (P (e i) j - P (e i) j₀)*w i at hh
    change ∑ i, (u i-w i)*P (e i) j = ∑ i, (u i-w i)*P (e i) j₀
    simp_rw [sub_mul, Finset.sum_sub_distrib] at hh ⊢
    simp only [mul_comm] at hh ⊢
    linarith
  have hsum : ∑ i, h i = 0 := by
    change ∑ i, (a i - m*x i) = 0
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hx.2, mul_one, sub_eq_zero]
  have hsupp (i : ι) (hi : x i = 0) : h i = 0 := by
    have hout : i ∉ range e := by rintro ⟨k,rfl⟩; exact (hpos k).ne' hi
    change extendByZero e z i - m*x i = _
    rw [extend_out e z i hout, hi]; ring
  have htight (j : κ) (hj : (x ᵥ* P) j = v) : (h ᵥ* P) j = t := by
    simp only [h,sub_vecMul,smul_vecMul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hj,hconst j hj,t]
  obtain ⟨hz,_⟩ := active_direction_zero P x v hx hg hmax hext h t hsum hsupp htight
  obtain ⟨i,hi,hxi⟩ := ho
  have hm : m = 0 := by
    have hv := congrFun hz i
    change extendByZero e z i - m*x i = 0 at hv
    rw [extend_out e z i hi, zero_sub, neg_eq_zero] at hv
    exact (mul_eq_zero.mp hv).resolve_right hxi.ne'
  ext j
  have hv := congrFun hz (e j)
  change extendByZero e z (e j) - m*x (e j) = 0 at hv
  simpa [extend_at, hm, z, sub_eq_zero] using hv

end Patience.Upper
