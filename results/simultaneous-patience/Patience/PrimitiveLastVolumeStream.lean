module
public import Patience.PrimitiveLastVolumeStack
public import Patience.PrimitiveHistory

/-! # Multiplying the successive distance certificates of a chronological prefix -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Primitive

/-- The normal frame is chosen from the old columns alone; after the ambient
dimension we use the empty frame (never tested in the volume product). -/
@[expose] public noncomputable def lastFrame {h j : ℕ} (A : Matrix (Fin h) (Fin j) ℝ) :
    Matrix (Fin (h-j)) (Fin h) ℝ :=
  if hj : j ≤ h then (last_normal_frame A (d := h-j) (by omega)).choose else 0

public theorem lastFrame_spec {h j : ℕ} (A : Matrix (Fin h) (Fin j) ℝ) (hj : j ≤ h) :
    (lastFrame A)*(lastFrame A)ᵀ=1 ∧ (lastFrame A)*A=0 := by
  unfold lastFrame
  rw [dite_eq_left hj]
  exact (last_normal_frame A (d := h-j) (by omega)).choose_spec

/-- Squared length of a column's projection into the chosen normal coordinates. -/
@[expose] public noncomputable def lastNorm {h j : ℕ} (A : Matrix (Fin h) (Fin j) ℝ)
    (z : Fin h → ℝ) := ∑ i, ((lastFrame A) *ᵥ z) i ^ 2

/-- Only pointwise good tests on the observed columns are required, not
mutual orthogonality of the chosen rows, nor any stochastic assumption. -/
public theorem last_volume_stream {h s t : ℕ} (hh : s+t=h)
    (X : ℕ → Fin h → ℝ) (P : Matrix (Fin s) (Fin h) ℝ)
    (hp : ∀ i,∑ j,P i j^2≤1) (δ : ℝ) (hd : 0<δ)
    (ht : ∀ j : Fin t, δ^2 ≤ lastNorm (headMatrix X (s+j.val)) (X (s+j.val))) :
    |(P * headMatrix X s).det| * δ^t ≤ |(headMatrix X h).det| := by
  classical
  let e : Fin s ⊕ Fin t ≃ Fin h := finSumFinEquiv.trans (finCongr hh)
  have he₁ (j : Fin s) : (e (.inl j)).val=j.val := rfl
  have he₂ (j : Fin t) : (e (.inr j)).val=s+j.val := rfl
  have hex (j : Fin t) := last_unit_row (lastFrame (headMatrix X (s+j.val)))
    (lastFrame_spec _ (by omega : s+j.val ≤ h)).1 (headMatrix X (s+j.val))
    (lastFrame_spec _ (by omega : s+j.val ≤ h)).2 (X (s+j.val)) δ hd (ht j)
  choose w hnorm horth hdiag using hex
  let W := Matrix.of w
  have zeroAt (i : Fin t) {j : ℕ} (hj : j < s+i.val) :
      w i ⬝ᵥ X j=0 := congrFun (horth i) (⟨j,hj⟩ : Fin (s+i.val))
  have hsub : (headMatrix X h).submatrix id (e ∘ Sum.inl) = headMatrix X s := by ext; rfl
  rw [←hsub]
  apply last_stack_det e _ _ W hp _ _ _ hd.le _
  · intro i
    change ∑ j, w i j^2≤1
    exact le_of_eq (by simpa [dotProduct,sq] using hnorm i)
  · intro i j
    exact zeroAt i (j := (e (.inl j)).val) (by rw [he₁]; omega)
  · intro i j hji
    exact zeroAt i (j := (e (.inr j)).val) (by rw [he₂]; omega)
  · intro i; exact hdiag i
end Patience.Primitive
