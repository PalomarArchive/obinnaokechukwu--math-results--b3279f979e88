module
public import Patience.UpperFairExtrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed integer matrices as fair reachability games -/
open Matrix Set
open scoped Matrix BigOperators ENNReal
namespace Patience.Fair
variable {α β : Type*}

/-- Split an integer entry into its positive and negative parts. -/
@[expose] public noncomputable def signedGame (M : Matrix α β ℤ) (q : ℕ) (hq : 0<q)
    (hM : ∀ i j, |M i j| ≤ q) : Game α β where
  win i j := max (M i j:ℝ) 0 / q
  loss i j := max (-(M i j:ℝ)) 0 / q
  win_nn _ _ := div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  loss_nn _ _ := div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  sum_le i j := by
    rw [← add_div,div_le_iff₀ (by exact_mod_cast hq : (0:ℝ)<q),one_mul]
    have h := abs_le.mp (hM i j)
    by_cases hz : 0≤M i j
    · have hr : (0:ℝ) ≤ M i j := by exact_mod_cast hz
      rw [max_eq_left hr,max_eq_right (neg_nonpos.mpr hr),add_zero]; exact_mod_cast h.2
    · have hr : (M i j:ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hz
      rw [max_eq_right hr,max_eq_left (neg_nonneg.mpr hr),zero_add]; exact_mod_cast (neg_le.mp h.1)

public theorem signed_grid (M : Matrix α β ℤ) (q : ℕ) (hq : 0<q) (hM : ∀ i j, |M i j|≤q) :
    TransitionGrid q (signedGame M q hq hM) := by
  intro i j
  rcases he : M i j with z|z
  · refine ⟨z,0,?_,?_,?_⟩
    · have hh := hM i j; rw [he] at hh; simpa using hh
    · simp [signedGame,he]
    · simp [signedGame,he]
  · refine ⟨0,z+1,?_,?_,?_⟩
    · have hh := (abs_le.mp (hM i j)).1; rw [he] at hh; omega
    · simp [signedGame,he]; left; linarith only [Nat.cast_nonneg (α := ℝ) z]
    · simp [signedGame,he,max_eq_left (show (0:ℝ)≤(z:ℝ)+1 by positivity)]

public theorem signed_diff (M : Matrix α β ℤ) (q : ℕ) (hq : 0<q) (hM : ∀ i j, |M i j|≤q) :
    let G := signedGame M q hq hM
    (q:ℝ) • (G.win-G.loss) = M.map (fun z:ℤ => (z:ℝ)) := by
  ext i j
  change (q:ℝ)*(max (M i j:ℝ) 0/q-max (-(M i j:ℝ)) 0/q)=(M i j:ℝ)
  rw [← sub_div,mul_comm,div_mul_cancel₀ _ (by exact_mod_cast hq.ne' : (q:ℝ)≠0)]
  rcases le_total 0 (M i j:ℝ) with h|h
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]

variable [Fintype α] [Fintype β]

omit [Fintype β] in
public theorem signed_row_local (M : Matrix α β ℤ) (q : ℕ) (hq : 0<q) (hM : ∀ i j, |M i j|≤q)
    (x : α → ℝ) :
    RowLocal (signedGame M q hq hM) x ↔
    RowGuarantee (M.map (fun z:ℤ => (z:ℝ))) x 0 ∧
    (∀ j, 0 < (x ᵥ* (signedGame M q hq hM).win) j + (x ᵥ* (signedGame M q hq hM).loss) j) := by
  rw [←signed_diff M q hq hM]
  simp only [RowLocal,RowGuarantee,vecMul_smul,vecMul_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    mul_nonneg_iff_of_pos_left (by exact_mod_cast hq : (0:ℝ)<q),sub_nonneg]

omit [Fintype α] in
public theorem signed_col_local (M : Matrix α β ℤ) (q : ℕ) (hq : 0<q) (hM : ∀ i j, |M i j|≤q)
    (y : β → ℝ) : ColLocal (signedGame M q hq hM) y ↔ ColGuarantee (M.map (fun z:ℤ => (z:ℝ))) y 0 := by
  rw [←signed_diff M q hq hM]
  simp only [ColLocal,ColGuarantee,smul_mulVec,sub_mulVec,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  exact ⟨fun h i => mul_nonpos_of_nonneg_of_nonpos hq0.le (sub_nonpos.mpr (h i)),
    fun h i => sub_nonpos.mp (nonpos_of_mul_nonpos_right (h i) hq0)⟩

omit [Fintype β] in
public theorem signed_absorbs (M : Matrix α β ℤ) (q : ℕ) (hq : 0<q) (hM : ∀ i j, |M i j|≤q)
    (x : α → ℝ) (hx : ∀ i,0<x i) (hc : ∀ j,∃ i,M i j≠0) (j : β) :
    0 < (x ᵥ* (signedGame M q hq hM).win) j + (x ᵥ* (signedGame M q hq hM).loss) j := by
  let G := signedGame M q hq hM
  change 0 < (∑ i,x i*G.win i j) + ∑ i,x i*G.loss i j
  rw [←Finset.sum_add_distrib]
  obtain ⟨i,hi⟩ := hc j
  apply Finset.sum_pos' (fun l _ => add_nonneg (mul_nonneg (hx l).le (G.win_nn l j)) (mul_nonneg (hx l).le (G.loss_nn l j)))
  refine ⟨i,Finset.mem_univ i,?_⟩
  rw [←mul_add]; apply mul_pos (hx i)
  change 0 < max (M i j:ℝ) 0/q + max (-(M i j:ℝ)) 0/q
  rw [←add_div]; apply div_pos _ (by exact_mod_cast hq)
  rcases lt_or_gt_of_ne hi with h|h
  · have hr : (M i j:ℝ)<0 := by exact_mod_cast h
    simpa [max_eq_right hr.le,max_eq_left (neg_nonneg.mpr hr.le)] using neg_pos.mpr hr
  · have hr : 0<(M i j:ℝ) := by exact_mod_cast h
    simpa [max_eq_left hr.le,max_eq_right (neg_nonpos.mpr hr.le)] using hr

end Patience.Fair
