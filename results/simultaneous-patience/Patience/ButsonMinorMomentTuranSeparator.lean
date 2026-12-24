module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Sós–Turán (1955), equations (8.6)–(8.9): a polynomial
separating the inside and outside roots yields a large shifted
power sum. Constructing that polynomial and proving its coefficient
bound are separate steps. -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset
noncomputable section

theorem source_sos_turan_separator_power_sum {n m : ℕ} (hn : 0<n)
    (z : Fin n → ℂ) (c : ℕ → ℂ)
    (hValue : ∀ i, (∑ j∈range n, c j*z i^(m+1+j))=0 ∨
      (∑ j∈range n, c j*z i^(m+1+j))=1)
    (hOne : ∃ i, (∑ j∈range n, c j*z i^(m+1+j))=1) :
    ∃ k : ℕ, m+1≤k ∧ k≤m+n ∧
      1≤‖∑ i, (z i)^k‖*(∑ j∈range n, ‖c j‖) := by
  let Q (i : Fin n) := ∑ j∈range n, c j*z i^(m+1+j)
  let F (j : ℕ) := ‖∑ i, z i^(m+1+j)‖
  have hnR : (range n).Nonempty := ⟨0,mem_range.mpr hn⟩
  obtain ⟨j,hj,hMax⟩ := (range n).exists_mem_eq_sup' hnR F
  have hle (i : ℕ) (hi : i∈range n) : F i≤F j := hMax ▸ le_sup' F hi
  obtain ⟨i,hi⟩ := hOne
  have hRe : 1≤(∑ i, Q i).re := by
    rw [Complex.re_sum]
    have hV (j : Fin n) : 0≤(Q j).re := by
      rcases hValue j with h|h
      · simp [Q,h]
      · simp [Q,h]
    have h := Finset.single_le_sum (s:=(univ : Finset (Fin n))) (f:=fun j => (Q j).re)
      (fun j _ => hV j) (mem_univ i)
    simpa only [Q,hi,Complex.one_re] using h
  refine ⟨m+1+j,by omega,by have := mem_range.mp hj; omega,?_⟩
  change 1≤F j*(∑ j∈range n, ‖c j‖)
  calc
    _ ≤ ‖∑ i, Q i‖ := hRe.trans (Complex.re_le_norm _)
    _ = ‖∑ j∈range n, c j*(∑ i, z i^(m+1+j))‖ := by
      unfold Q
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ j∈range n, ‖c j*(∑ i, z i^(m+1+j))‖ := norm_sum_le _ _
    _ ≤ ∑ i∈range n, ‖c i‖*F j := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hle i hi) (norm_nonneg _)
    _ = _ := by rw [← sum_mul,mul_comm]

end
end Patience.Sharp
end
