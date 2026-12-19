module

public import PositiveSquareEnergy.CycleRealization
public import PositiveSquareEnergy.Unicyclic

@[expose] public section

/-!
# The sign and tangent of the phase on odd cycles

The effective determinant stays in the right half-plane. The normalized
spectral phase therefore has the sign of the alternating real part of the
directed product in `lem:cycle`, including the case where this vanishes.
-/

namespace PositiveSquareEnergy

open Real SimpleGraph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem sign_arctan_twice_div (x b : ℝ) (hb : 0 < b) :
    Real.sign (arctan (2 * x / b)) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hn := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) hx) hb
    rw [Real.sign_of_neg (Real.arctan_lt_zero.mpr hn), Real.sign_of_neg hx]
  · simp [hx]
  · rw [Real.sign_of_pos (Real.arctan_pos.mpr (by positivity)), Real.sign_of_pos hx]

namespace Realization

variable (R : Realization G) {n : ℕ} [NeZero n] (e : cycleGraph n ≃g G)

/-- The full phase on an odd cycle is the principal arctangent of the component quotient. -/
theorem phase_eq_arctan_cycle (hn : 3 ≤ n) (ho : Odd n) {t : ℝ} (ht : 0 < t) :
    phase R.matrix R.hermitian t =
      arctan (2 * (-1 : ℝ) ^ ((n - 1) / 2) * (cycleProduct (R.cycleBase e)).re / R.cycleB e t) := by
  have hr (x : ℝ) (hx : 0 < x) : 0 < (R.effectiveMatrix x).det.re := by
    rw [R.det_effectiveMatrix_cycle_re e hn ho]
    exact R.cycleB_pos e hx
  have hp : phase R.matrix R.hermitian t = (R.effectiveMatrix t).det.arg :=
    R.phase_eq_arg_effectiveMatrix_of_re_pos hr ht
  rw [hp, arg_eq_arctan_of_re_pos _ (hr t ht), R.det_effectiveMatrix_cycle_re e hn ho,
    R.det_effectiveMatrix_cycle_im e hn ho]

include e in
theorem abs_phase_cycle_lt_pi_div_two (hn : 3 ≤ n) (ho : Odd n) {t : ℝ} (ht : 0 < t) :
    |phase R.matrix R.hermitian t| < π / 2 := by
  rw [R.phase_eq_arctan_cycle e hn ho ht]
  exact abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

theorem tan_phase_cycle (hn : 3 ≤ n) (ho : Odd n) {t : ℝ} (ht : 0 < t) :
    tan (phase R.matrix R.hermitian t) =
      2 * (-1 : ℝ) ^ ((n - 1) / 2) * (cycleProduct (R.cycleBase e)).re / R.cycleB e t := by
  rw [R.phase_eq_arctan_cycle e hn ho ht, Real.tan_arctan]

/-- The signed assertion of `lem:cycle`, with no nonvanishing hypothesis on Re p. -/
theorem phase_sign_cycle (hn : 3 ≤ n) (ho : Odd n) {t : ℝ} (ht : 0 < t) :
    Real.sign (phase R.matrix R.hermitian t) =
      Real.sign ((-1 : ℝ) ^ ((n - 1) / 2) * (cycleProduct (R.cycleBase e)).re) := by
  rw [R.phase_eq_arctan_cycle e hn ho ht, mul_assoc]
  exact sign_arctan_twice_div _ _ (R.cycleB_pos e ht)

theorem sign_baseWeight_sub_cost_cycle (hn : 3 ≤ n) (ho : Odd n) :
    Real.sign (R.baseWeight - R.cost) =
      Real.sign ((-1 : ℝ) ^ ((n - 1) / 2) * (cycleProduct (R.cycleBase e)).re) := by
  exact R.sign_baseWeight_sub_cost_of_phase _ fun _ ht => R.phase_sign_cycle e hn ho ht

theorem phase_cycle_three_nonpos (e₃ : cycleGraph 3 ≃g G) {t : ℝ} (ht : 0 < t) :
    phase R.matrix R.hermitian t ≤ 0 := by
  by_contra! hp
  have hs := R.phase_sign_of_three e₃.toEquiv ht
  have hn := R.triangleCondition (e₃ 0) (e₃ 1) (e₃ 2) (e₃.map_adj_iff.mpr (by decide))
    (e₃.map_adj_iff.mpr (by decide)) (e₃.map_adj_iff.mpr (by decide))
  change 0 ≤ (R.base (e₃.toEquiv 0) (e₃.toEquiv 1) * R.base (e₃.toEquiv 1) (e₃.toEquiv 2) *
    R.base (e₃.toEquiv 2) (e₃.toEquiv 0)).re at hn
  rw [Real.sign_of_pos hp] at hs
  rcases hn.eq_or_lt with h | h
  · rw [← h, Real.sign_zero] at hs
    norm_num at hs
  · rw [Real.sign_of_pos h] at hs
    norm_num at hs

end Realization

theorem longOddCycleSign : LongOddCycleSign.{u} := by
  intro V fv dv G n ho hn e R h t ht
  let : NeZero n := ⟨by omega⟩
  rw [R.phase_sign_cycle e (by omega) ho ht, R.cycleProduct_eq_one e (by omega) h]
  rw [Complex.one_re, mul_one]
  rcases Nat.even_or_odd ((n - 1) / 2) with he | he
  · rw [he.neg_one_pow, Real.sign_of_pos zero_lt_one]
  · rw [he.neg_one_pow, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]

/-- The strict ordinary sign in `cor:unicyclic` for every chosen odd simple cycle. -/
theorem graphPositiveEnergy_sign_of_unicyclic_odd [DecidableRel G.Adj] (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V) {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    (ho : Odd p.length) :
    Real.sign ((Fintype.card V : ℝ) - graphPositiveEnergy G) =
      (-1 : ℝ) ^ ((p.length - 1) / 2) := by
  exact graphPositiveEnergy_sign_of_longOddCycleSign longOddCycleSign hc hm p hp ho

end PositiveSquareEnergy
