module

public import Patience.TourGrid

/-! # Explicit, unimodular Euler-tour inverse amplifier
Given the normalized Hadamard matrix specified by the construction, the actual
physical pinned grid matrix has determinant of absolute value one and a single
inverse entry at least `(qr/2)^(r(r-1)-1)/r` in absolute value. -/

@[expose] public section
namespace Patience.Tour
open Matrix Finset
noncomputable section
variable {k : ℕ} (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
variable (hg : Hᵀ * H = ((k+1 : ℕ) : ℝ) • 1)

theorem grid_inverse_amplification (hk : 0 < k)
    (hc : ∀ i, H i 0 = 1) (hs : ∀ i j, H i j = 1 ∨ H i j = -1) (q : ℝ) :
    ∃ i j : (Fin (k+1) × Fin (k+1)) ⊕ Fin (k+1),
      (q * ((k+1 : ℕ) : ℝ)/2)^((k+1)*k-1) / ((k+1 : ℕ) : ℝ) ≤
        |(gridPinned H hg q)⁻¹ i j| := by
  classical
  have hlen : 0 < length k := by rw [length_eq]; exact Nat.mul_pos (Nat.succ_pos k) hk
  let a : Fin (length k) := ⟨length k-1, by omega⟩
  let u : Fin (length k) := ⟨0,hlen⟩
  let G := gridFrame H hg
  let A := gridPinned H hg q
  let M := A⁻¹.toBlocks₁₁
  let b := q * ((k+1 : ℕ) : ℝ)/2
  let W := constantBlock k b
  have hF := read_constant H (Nat.succ_pos k) hg (labels k) 0 hc (labels_constant k)
  have he := G.project_main_inverse b W (groupRead 0) hF
  have hp := congrArg (fun N : Matrix (Fin (length k)) (Fin (length k)) ℝ => N a u) he
  change (G.V * M * G.U) a u = (resolvent (length k) b) a u at hp
  rw [resolvent_apply, hadamard_pairing] at hp
  have hp' : _ = b ^ ((k+1)*k-1) := hp.trans (by simp [a,u,length_eq])
  have hsign' (i j : Fin (k+1)) : |H i j| = 1 := by rcases hs i j with h|h <;> simp [h]
  have hsg := signed_grid_entry (Nat.succ_pos k) (fun i => H i (col k a))
    (fun j => H j (col k u)) (fun i => hsign' _ _) (fun i => hsign' _ _)
    (Matrix.of fun i j => M (i,grp k a) (j,grp k u)) (b^((k+1)*k-1))
    (by
      change (∑ j, (∑ i, H i _ * M _ _) * H j _) = _
      rw [← hp', ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), one_mul]
      rfl)
  obtain ⟨i,j,hij⟩ := hsg
  exact ⟨.inl (i,grp k a),.inl (j,grp k u),hij⟩

/-- Finite grid membership with an actual bounded natural witness. -/
theorem grid_bounded_natural (hc : ∀ i, H i 0 = 1)
    (hs : ∀ i j, H i j = 1 ∨ H i j = -1) (q : ℕ) (hq : 1 ≤ q)
    (i j : (Fin (k+1) × Fin (k+1)) ⊕ Fin (k+1)) :
    ∃ t : Fin (q+1), gridPinned H hg (q : ℝ) i j = (t : ℕ) := by
  rcases pinned_grid H hg hc hs q i j with h|h|h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨⟨1,by omega⟩, by simpa using h⟩
  · exact ⟨Fin.last q,h⟩

/-- The unit determinant conclusion in the original coordinates, not just
in the shift basis. -/
theorem grid_abs_det (hc : ∀ i, H i 0 = 1) (q : ℝ) : |(gridPinned H hg q).det| = 1 := by
  have h := pinned_grid_det_sq H hg hc q
  rcases sq_eq_one_iff.mp h with h|h <;> simp [h]

end
end Patience.Tour
