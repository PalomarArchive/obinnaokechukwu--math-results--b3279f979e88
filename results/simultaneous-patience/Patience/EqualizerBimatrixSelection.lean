module
public import Patience.EqualizerBimatrixDirections
/-! # Selecting independent original payoff rows
This is the linear-algebra core of UpperVertex with the optimizer-specific
hypotheses replaced by its active-kernel property. -/
open Matrix Set Patience.Upper
open scoped Matrix BigOperators
namespace Patience.Bimatrix
private def eliminated {b : ℕ} {κ : Type*} (G : Matrix (Fin (b+1)) κ ℝ) :
    Matrix κ (Fin (b+1)) ℝ :=
  Matrix.of fun j => Fin.cons (-1) (fun i => G i.succ j - G 0 j)

private def direction {b : ℕ} (z : Fin (b+1) → ℝ) : Fin (b+1) → ℝ :=
  Fin.cons (-(∑ i : Fin b, z i.succ)) (fun i => z i.succ)

private theorem eliminated_formula {b : ℕ} {κ : Type*} (G : Matrix (Fin (b+1)) κ ℝ)
    (z : Fin (b+1) → ℝ) (j : κ) :
    (eliminated G *ᵥ z) j = (direction z ᵥ* G) j - z 0 := by
  simp [eliminated, direction, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_succ,
    mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_comm]
  ring

/-- Select tight original rows from injectivity of the two-sided
active equations, with no zero-sum or optimization premises. -/
public theorem choose_active_rows {b : ℕ} {κ : Type*} [Fintype κ]
    (G : Matrix (Fin (b+1)) κ ℝ) (x : Fin (b+1) → ℝ) (v : ℝ)
    (hker : ∀ h t, (∑ i,h i)=0 → (∀ j,(x ᵥ* G) j=v → (h ᵥ* G) j=t) → h=0 ∧ t=0) :
    ∃ e : Fin (b+1) ↪ κ, (∀ i, (x ᵥ* G) (e i) = v) ∧
      (activeMatrix (Matrix.of fun i j => G j (e i))).det ≠ 0 := by
  classical
  let T := {j : κ // (x ᵥ* G) j = v}
  let B : Matrix T (Fin (b+1)) ℝ := (eliminated G).submatrix Subtype.val id
  have hinj : Function.Injective B.mulVec := by
    intro a c hac
    let z := a-c
    have hz : B *ᵥ z = 0 := by simp [z, mulVec_sub, hac]
    have hr : ∀ j : T, (eliminated G *ᵥ z) j.1 = 0 := congrFun hz
    obtain ⟨hh,ht⟩ := hker (direction z) (z 0)
      (by simp [direction, Fin.sum_univ_succ])
      (fun j hj => sub_eq_zero.mp ((eliminated_formula G z j).symm.trans (hr ⟨j,hj⟩)))
    apply sub_eq_zero.mp
    ext i
    cases i using Fin.cases with
    | zero => exact ht
    | succ i => exact congrFun hh i.succ
  obtain ⟨e, hdet⟩ := exists_nonsingular_row_minor B hinj
  let f : Fin (b+1) ↪ κ := e.trans ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨f, fun i => (e i).2, ?_⟩
  let K : Matrix (Fin (b+1)) (Fin (b+1)) ℝ := Matrix.of fun i j => G j (f i)
  have hBij : Function.Injective (B.submatrix e id).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  apply (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (show Function.Injective (activeMatrix K).mulVec from ?_)) |>.ne_zero
  intro a c heq
  let w := a-c
  have hw : activeMatrix K *ᵥ w = 0 := by simp [w, mulVec_sub, heq]
  have norm : ∑ j : Fin (b+1), w j.succ = 0 := by
    simpa [activeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hw 0
  have row (i : Fin (b+1)) : ∑ j : Fin (b+1), K i j * w j.succ = w 0 := by
    have := congrFun hw i.succ
    simp [activeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at this
    rw [Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one]
    linarith
  let z : Fin (b+1) → ℝ := Fin.cons (w 0) (fun i => w i.succ.succ)
  have recov : direction z = fun j : Fin (b+1) => w j.succ := by
    ext j
    cases j using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ] at norm
      change -(∑ j : Fin b, w j.succ.succ) = w (0 : Fin (b+1)).succ
      linarith
    | succ j => rfl
  have hz : B.submatrix e id *ᵥ z = 0 := by
    funext i
    change (eliminated G *ᵥ z) (f i) = 0
    rw [eliminated_formula, recov]
    change (∑ j : Fin (b+1), w j.succ * G j (f i)) - w 0 = 0
    have h := row i
    change ∑ j : Fin (b+1), G j (f i) * w j.succ = w 0 at h
    simpa only [mul_comm, sub_eq_zero] using h
  have z0 : z = 0 := hBij (hz.trans (mulVec_zero _).symm)
  apply sub_eq_zero.mp
  change w = 0
  ext i
  cases i using Fin.cases with
  | zero => exact congrFun z0 0
  | succ i =>
    have hi := congrFun recov i
    cases i using Fin.cases <;> simpa [z0, direction] using hi.symm

end Patience.Bimatrix
