module

public import Patience.TourAmplification

/-! # Identity padding
Appending independent identity coordinates preserves the exact grid,
determinant, and amplified inverse entry of the Euler-tour matrix.
-/

@[expose] public section
namespace Patience.Tour
open Matrix
noncomputable section
variable {k : ℕ} (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
variable (hg : Hᵀ * H = ((k+1 : ℕ) : ℝ) • 1)

def padded (q : ℝ) (p : ℕ) := fromBlocks (gridPinned H hg q) 0 0 (1 : Matrix (Fin p) (Fin p) ℝ)

theorem padded_det_abs (hc : ∀ i, H i 0 = 1) (q : ℝ) (p : ℕ) :
    |(padded H hg q p).det| = 1 := by
  simp [padded,grid_abs_det H hg hc]

theorem padded_inverse_formula (hc : ∀ i, H i 0 = 1) (q : ℝ) (p : ℕ) :
    (padded H hg q p)⁻¹ = fromBlocks (gridPinned H hg q)⁻¹ 0 0 (1 : Matrix (Fin p) (Fin p) ℝ) := by
  have hne : (gridPinned H hg q).det ≠ 0 := by
    intro hh
    have := grid_abs_det H hg hc q
    simp [hh] at this
  apply Matrix.inv_eq_right_inv
  simp [padded, fromBlocks_multiply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne), fromBlocks_one]

theorem padded_inverse_amplification (hk : 0 < k)
    (hc : ∀ i, H i 0 = 1) (hs : ∀ i j, H i j = 1 ∨ H i j = -1) (q : ℝ) (p : ℕ) :
    ∃ i j, (q * ((k+1 : ℕ) : ℝ)/2)^((k+1)*k-1) / ((k+1 : ℕ) : ℝ) ≤
        |(padded H hg q p)⁻¹ i j| := by
  obtain ⟨i,j,hij⟩ := grid_inverse_amplification H hg hk hc hs q
  exact ⟨Sum.inl i, Sum.inl j, by simpa [padded_inverse_formula H hg hc q p] using hij⟩

theorem padded_grid (hc : ∀ i, H i 0 = 1) (hs : ∀ i j, H i j = 1 ∨ H i j = -1)
    (q : ℕ) (hq : 1 ≤ q) (p : ℕ) (i j : ((Fin (k+1) × Fin (k+1)) ⊕ Fin (k+1)) ⊕ Fin p) :
    ∃ t : Fin (q+1), padded H hg (q : ℝ) p i j = (t : ℕ) := by
  rcases i with i|i <;> rcases j with j|j
  · exact grid_bounded_natural H hg hc hs q hq i j
  · exact ⟨0, by simp [padded]⟩
  · exact ⟨0, by simp [padded]⟩
  · by_cases h : i=j
    · exact ⟨⟨1,by omega⟩, by simp [padded,h]⟩
    · exact ⟨0, by simp [padded,h]⟩

end
end Patience.Tour
