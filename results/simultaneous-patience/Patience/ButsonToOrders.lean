module
public import Patience.ButsonExistence
public import Patience.OrdersProduct
/-! # From rational row-orthogonal signs to normalized integral Hadamard data -/
@[expose] public section
namespace Patience.Sharp
open Matrix

theorem available_of_rational_hadamard {n : ℕ} (h : ButsonTowers.HadamardExists n) :
    Orders.Available n := by
  classical
  obtain ⟨H,hn,hs,hg⟩ := h
  have hn' : 0<n := by simpa using hn
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if H j i=1 then 1 else -1
  have ha (i j : Fin n) : A i j=1 ∨ A i j= -1 := by dsimp [A]; split <;> simp
  have he (i j : Fin n) : (A i j : ℚ)=H j i := by
    rcases hs j i with hx|hx <;> norm_num [A,hx]
  refine Orders.available_of_sign_orth (Fintype.card_fin n) A ⟨0,hn'⟩ ha ?_
  ext i j
  have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) hg
  change (H*Hᵀ) i j = _ at hh
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,Fintype.card_fin] at hh ⊢
  simp only [←he] at hh
  exact_mod_cast hh
end Patience.Sharp
