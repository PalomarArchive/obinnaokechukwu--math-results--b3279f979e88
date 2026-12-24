module
public import Patience.EqualizerConversionExplicit
public import Patience.ExtremalRectangular
import Mathlib.Tactic.Linarith

/-! # Unit padding of a large inverse
The padding does not change the maximum inverse entry; on the added indices
both middle solves just read off the associated perturbed integer coordinate. -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Conversion
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[expose] public def padIdentity (A : Matrix ι ι ℤ) (p : ℕ) : Matrix (ι ⊕ Fin p) (ι ⊕ Fin p) ℤ :=
  fromBlocks A 0 0 1

public theorem padIdentity_unit {A : Matrix ι ι ℤ} (hu : IsUnit A) (p : ℕ) :
    IsUnit (padIdentity A p) := by rw [padIdentity,isUnit_fromBlocks_zero₂₁]; exact ⟨hu,isUnit_one⟩

omit [Fintype ι] [DecidableEq ι] in
public theorem padIdentity_grid (q : ℕ) (hq : 0 < q) (A : Matrix ι ι ℤ)
    (hg : IsPayoffGrid q (realMatrix A)) (p : ℕ) : IsPayoffGrid q (realMatrix (padIdentity A p)) := by
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · exact hg i j
  · exact ⟨0,Nat.zero_le _,by simp [padIdentity,realMatrix]⟩
  · exact ⟨0,Nat.zero_le _,by simp [padIdentity,realMatrix]⟩
  · by_cases he : i=j
    · exact ⟨1,hq,by simp [padIdentity,realMatrix,he]⟩
    · exact ⟨0,Nat.zero_le _,by simp [padIdentity,realMatrix,he]⟩

public theorem padIdentity_inv {A : Matrix ι ι ℤ} (hu : IsUnit A) (p : ℕ) :
    (padIdentity A p)⁻¹ = padIdentity A⁻¹ p := by
  apply Matrix.inv_eq_right_inv
  simp [padIdentity,fromBlocks_multiply,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),fromBlocks_one]

public theorem padIdentity_max {A : Matrix ι ι ℤ} (hu : IsUnit A)
    (a b : ι) (hm : ∀ i j, |A⁻¹ i j| ≤ |A⁻¹ a b|) (p : ℕ) (i j : ι ⊕ Fin p) :
    |(padIdentity A p)⁻¹ i j| ≤ |(padIdentity A p)⁻¹ (.inl a) (.inl b)| := by
  rw [padIdentity_inv hu]
  have hU : IsUnit A⁻¹ := isUnit_nonsing_inv_iff.mpr hu
  obtain ⟨c,hc⟩ : ∃ c, A⁻¹ a c ≠ 0 := by
    by_contra! hh; exact ((isUnit_iff_isUnit_det _).mp hU).ne_zero (det_eq_zero_of_row_eq_zero a hh)
  have h := (Int.one_le_abs hc).trans (hm a c)
  rcases i with i|i <;> rcases j with j|j <;> simp [padIdentity]
  · exact hm i j
  · by_cases he : i=j <;> simp [Matrix.one_apply,he,h]

public theorem padIdentity_solve {A : Matrix ι ι ℤ} (hu : IsUnit A) (p : ℕ)
    (z : ι ⊕ Fin p → ℝ) (u : Fin p) :
    (realMatrix ((padIdentity A p)⁻¹) *ᵥ z) (.inr u) = z (.inr u) ∧
    ((realMatrix ((padIdentity A p)⁻¹))ᵀ *ᵥ z) (.inr u) = z (.inr u) := by
  rw [padIdentity_inv hu]
  constructor <;>
    simp [mulVec,dotProduct,Fintype.sum_sum_type,realMatrix,padIdentity,Matrix.one_apply,ite_mul]

/-- k distinct small masses suffice; no order-statistic multiplicity is
inferred from the support size alone. -/
public theorem cost_lower_of_slots {κ : Type*} [Fintype κ] (x : κ → ℝ) {k : ℕ}
    (E : Fin (k+1) ↪ κ) {L D : ℝ}
    (hpos : ∀ i, 0 < x i) (he : ∀ j, x (E j) ≤ D/L) :
    L/D ≤ rankCost x (k+1) := by
  classical
  let t := (positiveSupport x).filter (fun i => x i ≤ D/L)
  have hsub : Finset.univ.map E ⊆ t := by
    intro i hi; obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨(mem_positiveSupport x _).mpr (hpos _),he j⟩
  have hcard : k+1 ≤ t.card := by
    simpa only [Finset.card_map,Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card hsub
  have hk : k < (positiveSupport x).card := Nat.lt_of_succ_le <| hcard.trans (Finset.card_le_card (Finset.filter_subset ..))
  have htop := (rankProb_succ_le_iff_count x hk (D/L)).mpr hcard
  have hp := rankProb_succ_pos x (by simpa using hk)
  change L/D ≤ (rankProb x (k+1))⁻¹
  simpa only [inv_div] using inv_anti₀ hp htop

end Patience.Conversion
