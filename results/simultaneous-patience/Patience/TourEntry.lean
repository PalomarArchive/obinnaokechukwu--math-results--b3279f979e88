module

public import Patience.TourHadamard
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Inverse amplification in the original coordinate system
Select one group at each end of the shift. The terminal inverse coefficient
is a signed pairing of the physical inverse on those two groups, divided by the
order of the Hadamard matrix. The triangle inequality gives a large entry.
-/

@[expose] public section
namespace Patience.Tour
open Matrix Finset
noncomputable section

theorem Frame.project_main_inverse {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    {s r : ℕ} (H : Frame R I s r) (b : R) (W : Matrix (Fin r) (Fin r) R)
    (F : Matrix (Fin r) I R) (hF : F * H.E = 1) :
    H.V * ((H.phys b W F)⁻¹).toBlocks₁₁ * H.U = resolvent s b := by
  have he := H.phys_inverse_coordinates b W F hF
  generalize H.phys b W F = A at he ⊢
  rw [← fromBlocks_toBlocks A⁻¹] at he
  have hh := congrArg Matrix.toBlocks₁₁ he
  simpa [Frame.Q, Frame.P, fromBlocks_multiply, pinnedInverse] using hh

theorem signed_grid_entry {r : ℕ} (hr : 0 < r) (u v : Fin r → ℝ)
    (hu : ∀ i, |u i| = 1) (hv : ∀ i, |v i| = 1)
    (M : Matrix (Fin r) (Fin r) ℝ) (z : ℝ)
    (hp : ∑ j, (∑ i, u i * M i j) * v j = r * z) :
    ∃ i j, z / r ≤ |M i j| := by
  classical
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  by_contra! h
  have hcol (j : Fin r) : |(∑ i, u i * M i j) * v j| < z := by
    rw [abs_mul, hv, mul_one]
    calc
      |∑ i, u i * M i j| ≤ ∑ i, |u i * M i j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |M i j| := by simp [abs_mul, hu]
      _ < ∑ _i : Fin r, z / r := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun i _ => h i j)
      _ = z := by simp [nsmul_eq_mul]; field_simp
  have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hcol j)
  have hle := Finset.abs_sum_le_sum_abs (fun j => (∑ i, u i * M i j) * v j) Finset.univ
  rw [hp] at hle
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge (le_abs_self ((r : ℝ) * z))) (lt_of_le_of_lt hle hlt)

theorem hadamard_pairing {s r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (hr : 0 < r) (h : Hᵀ * H = (r : ℝ) • 1)
    (lab : (Fin s ⊕ Fin r) ≃ (Fin r × Fin r))
    (M : Matrix (Fin r × Fin r) (Fin r × Fin r) ℝ) (a k : Fin s) :
    let G := hadamardFrame H hr h lab
    (G.V * M * G.U) a k =
      (r : ℝ)⁻¹ * ∑ j, (∑ i, H i (lab (Sum.inl a)).1 *
        M (i,(lab (Sum.inl a)).2) (j,(lab (Sum.inl k)).2)) * H j (lab (Sum.inl k)).1 := by
  dsimp only
  change (((groupDual H).submatrix (fun a => lab (.inl a)) id * M *
    (groupBasis H).submatrix id (fun k => lab (.inl k))) a k) = _
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    groupDual, groupBasis, Matrix.blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.transpose_apply, id_eq, ite_mul, zero_mul, mul_ite, mul_zero]
  simp [← Finset.mul_sum, mul_assoc]

/-- Among the physical main-group entries of the pinned inverse there is one
of magnitude at least the terminal coefficient divided by the block order. -/
theorem hadamard_inverse_entry {s r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (hr : 0 < r) (hg : Hᵀ * H = (r : ℝ) • 1)
    (hsign : ∀ i j, H i j = 1 ∨ H i j = -1)
    (lab : (Fin (s+1) ⊕ Fin r) ≃ (Fin r × Fin r)) (first : Fin r)
    (hc : ∀ i, H i first = 1) (hlab : ∀ g, lab (Sum.inr g) = (first,g))
    (b : ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    let G := hadamardFrame H hr hg lab
    let A := G.phys b W (groupRead first)
    ∃ i j : Fin r, b^s / r ≤ |A⁻¹ (Sum.inl (i,(lab (Sum.inl (Fin.last s))).2))
        (Sum.inl (j,(lab (Sum.inl 0)).2))| := by
  classical
  dsimp only
  let G := hadamardFrame H hr hg lab
  let M := ((G.phys b W (groupRead first))⁻¹).toBlocks₁₁
  have hF := read_constant H hr hg lab first hc hlab
  have he := G.project_main_inverse b W (groupRead first) hF
  have hp := congrArg (fun N : Matrix (Fin (s+1)) (Fin (s+1)) ℝ => N (Fin.last s) 0) he
  change (G.V * M * G.U) (Fin.last s) 0 = (resolvent (s+1) b) (Fin.last s) 0 at hp
  rw [resolvent_last_first, hadamard_pairing] at hp
  have hsign' (i j : Fin r) : |H i j| = 1 := by rcases hsign i j with h|h <;> simp [h]
  apply signed_grid_entry hr (fun i => H i (lab (.inl (Fin.last s))).1)
      (fun j => H j (lab (.inl 0)).1) (fun i => hsign' _ _) (fun i => hsign' _ _)
      (Matrix.of fun i j => M (i,(lab (.inl (Fin.last s))).2) (j,(lab (.inl 0)).2))
      (b^s)
  change (∑ j, (∑ i, H i _ * M _ _) * H j _) = _
  rw [← hp, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)), one_mul]

end
end Patience.Tour
