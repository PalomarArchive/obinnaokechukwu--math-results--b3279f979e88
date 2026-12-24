module
public import Patience.PrimitiveAtoms
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp

/-! # The uniform support-size atom estimate in the sparse phase -/

namespace Patience.Primitive.FiniteLaw

private theorem bits_reindex {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    (e : i ≃ j) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (E : (j → Bool) → Prop) :
    (bits j u hu hu').prob E = (bits i u hu hu').prob (fun x => E (x ∘ e.symm)) := by
  classical
  let g := e.arrowCongr (Equiv.refl Bool)
  unfold prob
  rw [← g.sum_comp]
  apply Finset.sum_congr rfl; intro x _
  change (if E (x ∘ e.symm) then _ else 0) = _
  by_cases he : E (x ∘ e.symm)
  · simp only [he, ite_true, bits, independent_weight]
    rw [← e.prod_comp (fun k => (coin u hu hu').weight (g x k))]
    simp [g]
  · simp [he]

private theorem bits_split_bound {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (E : (i ⊕ j → Bool) → Prop) (c : ℝ)
    (hc : ∀ y : j → Bool, (bits i u hu hu').prob (fun x => E (Sum.elim x y)) ≤ c) :
    (bits (i ⊕ j) u hu hu').prob E ≤ c := by
  classical
  let g := (Equiv.sumArrowEquivProdArrow i j Bool).symm
  unfold prob
  rw [← g.sum_comp, Fintype.sum_prod_type_right]
  have hweight (x : i → Bool) (y : j → Bool) :
      (bits (i ⊕ j) u hu hu').weight (g (x,y)) =
        (bits i u hu hu').weight x * (bits j u hu hu').weight y := by
    simp [bits, independent_weight, Fintype.prod_sum_type, g]
  calc
    _ = ∑ y, (bits i u hu hu').prob (fun x => E (Sum.elim x y)) * (bits j u hu hu').weight y := by
      apply Finset.sum_congr rfl; intro y _
      unfold prob
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      rw [hweight]
      change (if E (Sum.elim x y) then _ else 0) = _
      by_cases he : E (Sum.elim x y) <;> simp [he]
    _ ≤ ∑ y, c * (bits j u hu hu').weight y := Finset.sum_le_sum
      (fun y _ => mul_le_mul_of_nonneg_right (hc y) ((bits j u hu hu').nonneg _))
    _ = c := by rw [← Finset.mul_sum, (bits _ _ _ _).total, mul_one]

/-- For t supported nonzero coefficients, every atom has mass at most
exp(−min(tu,1)/8). Coefficients may repeat or cancel, and the additive group is
arbitrary, so the same estimate applies in every prime field and over the rationals. -/
public theorem supported_atom_bound {i G : Type} [Fintype i] [DecidableEq i] [AddCommGroup G]
    (c : i → G) (hc : ∀ j, c j ≠ 0) (a : G) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/2) :
    (bits i u hu.le (by linarith)).prob (fun x => (∑ j, if x j then c j else 0) = a) ≤
      Real.exp (-min ((Fintype.card i : ℝ)*u) 1 / 8) := by
  classical
  have hu1 : u ≤ 1 := by linarith
  let n := Fintype.card i
  let k := min n ⌊(2*u)⁻¹⌋₊
  have h2u : 0 < 2*u := by positivity
  have hfloor : (⌊(2*u)⁻¹⌋₊ : ℝ) ≤ (2*u)⁻¹ := Nat.floor_le (by positivity)
  have hkle : (k : ℝ)*u ≤ 1/2 := by
    have hk : (k : ℝ) ≤ (⌊(2*u)⁻¹⌋₊ : ℕ) := by exact_mod_cast (min_le_right n ⌊(2*u)⁻¹⌋₊)
    have h := hk.trans hfloor
    rw [inv_eq_one_div] at h
    have he := (le_div_iff₀ h2u).mp h
    linarith
  have hkbig : min ((n:ℝ)*u) 1 / 8 ≤ (k:ℝ)*u/2 := by
    by_cases h : n ≤ ⌊(2*u)⁻¹⌋₊
    · have he : k = n := min_eq_left h
      rw [he]
      have hm := min_le_left ((n:ℝ)*u) 1
      nlinarith [show 0 ≤ (n:ℝ)*u by positivity]
    · have he : k = ⌊(2*u)⁻¹⌋₊ := min_eq_right (le_of_not_ge h)
      have h1 : 1 ≤ k := by
        rw [he, Nat.one_le_floor_iff, inv_eq_one_div, le_div_iff₀ h2u]; linarith
      have ht := Nat.lt_floor_add_one ((2*u)⁻¹)
      rw [← he] at ht
      have hh : (2*u)⁻¹ < 2*(k:ℝ) := by
        have : (1:ℝ) ≤ k := by exact_mod_cast h1
        linarith
      rw [inv_eq_one_div] at hh
      have hh' := (div_lt_iff₀ h2u).mp hh
      have hm := min_le_right ((n:ℝ)*u) (1:ℝ)
      linarith
  let j := Fin (n-k)
  let e : (Fin k ⊕ j) ≃ i := Fintype.equivOfCardEq (by
    change Fintype.card (Fin k ⊕ Fin (n-k)) = n
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    have : k ≤ n := min_le_left ..; omega)
  have hsplit : (bits i u hu.le hu1).prob (fun x => (∑ l, if x l then c l else 0) = a) ≤ 1-k*u/2 := by
    rw [bits_reindex e]
    apply bits_split_bound
    intro y
    let b := a - ∑ l, if y l then c (e (Sum.inr l)) else 0
    have hlocal := local_atom_bound (fun l : Fin k => c (e (Sum.inl l))) (fun l => hc _) b u hu.le hu1
      (by simpa using hkle)
    have he (x : Fin k → Bool) :
        (∑ l, if ((Sum.elim x y) ∘ e.symm) l then c l else 0) = a ↔
          (∑ l : Fin k, if x l then c (e (Sum.inl l)) else 0) = b := by
      rw [← e.sum_comp (fun l => if ((Sum.elim x y) ∘ e.symm) l then c l else 0)]
      simp [b,Fintype.sum_sum_type,eq_sub_iff_add_eq]
      rfl
    rw [prob_congr _ he]
    simpa using hlocal
  refine hsplit.trans ?_
  have he := Real.add_one_le_exp (-min ((n:ℝ)*u) 1 / 8)
  dsimp [n] at he hkbig
  linarith

end Patience.Primitive.FiniteLaw
