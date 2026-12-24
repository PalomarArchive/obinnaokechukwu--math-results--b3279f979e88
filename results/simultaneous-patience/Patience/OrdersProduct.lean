module
public import Patience.OrdersPaley
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! # Normalization, tensor products and the Walsh base -/
open Matrix
open scoped Kronecker
namespace Patience.Orders
noncomputable section

private theorem sign_mul {x y : ℤ} (hx : x=1 ∨ x = -1) (hy : y=1 ∨ y = -1) :
    x*y = 1 ∨ x*y = -1 := by rcases hx with h|h <;> rcases hy with h'|h' <;> simp [h,h']
private theorem sign_sq {x : ℤ} (hx : x=1 ∨ x = -1) : x*x=1 := by rcases hx with h|h <;> simp [h]

public theorem available_of_sign_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Fintype.card ι = n) (H : Matrix ι ι ℤ) (a : ι)
    (hs : ∀ i j, H i j = 1 ∨ H i j = -1) (ho : Hᵀ*H = (Fintype.card ι : ℤ) • 1) : Available n := by
  let N : Matrix ι ι ℤ := fun i j => H i a * H a a * H a j * H i j
  have hn (i j) : N i j = 1 ∨ N i j = -1 := sign_mul (sign_mul (sign_mul (hs i a) (hs a a)) (hs a j)) (hs i j)
  have hx (i j) : H i j * H i j = 1 := sign_sq (hs i j)
  apply available_of_table e N a hn
  · ext i j
    have hi (t : ι) : N t i*N t j = (H a i*H a j)*(H t i*H t j) := by
      calc
        N t i*N t j = (H t a*H t a)*(H a a*H a a)*((H a i*H a j)*(H t i*H t j)) := by unfold N; ring
        _ = _ := by rw [hx,hx,one_mul,one_mul]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,hi,← Finset.mul_sum]
    change _ * (Hᵀ * H) i j = _
    rw [ho]; by_cases h : i=j <;> simp [h,hx]
  · intro j
    exact (show N a j = (H a a * H a a)*(H a j*H a j) by unfold N; ring).trans (by rw [hx,hx,one_mul])
  · intro i
    exact (show N i a = (H i a * H i a)*(H a a*H a a) by unfold N; ring).trans (by rw [hx,hx,one_mul])

public theorem available_mul {n m : ℕ} (hn : Available n) (hm : Available m) : Available (n*m) := by
  obtain ⟨H,hH,i,hi,hi'⟩ := hn
  obtain ⟨J,hJ,j,hj,hj'⟩ := hm
  let f := finProdFinEquiv (m := n) (n := m)
  refine ⟨(H ⊗ₖ J).reindex f f,(hH.kronecker hJ).reindex f f,f (i,j),?_,?_⟩
  · intro z; simp [Matrix.reindex_apply,hi,hj]
  · intro z; simp [Matrix.reindex_apply,hi',hj']

public theorem available_one : Available 1 := by
  let H : Matrix (Fin 1) (Fin 1) ℤ := 1
  apply available_of_table (ι := Fin 1) (by simp) H 0
  · rintro i j; obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0; simp [H]
  · simp [H]
  · intro j; obtain rfl := Subsingleton.elim j 0; simp [H]
  · intro i; obtain rfl := Subsingleton.elim i 0; simp [H]

public theorem available_two : Available 2 := by
  let H : Matrix (Fin 2) (Fin 2) ℤ := fun i j => if i=1 ∧ j=1 then -1 else 1
  apply available_of_table (ι := Fin 2) (by simp) H 0
  · intro i j; unfold H; split <;> simp
  · decide +revert
  · intro j; simp [H]
  · intro i; simp [H]

public theorem available_pow {n : ℕ} (h : Available n) (k : ℕ) : Available (n^k) := by
  induction k with
  | zero => simpa using available_one
  | succ k ih => simpa only [pow_succ] using available_mul ih h

end
end Patience.Orders
