module
public import Patience.EqualizerTourCore
public import Patience.EqualizerShield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact signed mass of the Euler-game border
The sign separation expresses both distinguished masses as nonnegative
pieces of the one-norm. It simultaneously produces unit coordinates,
a large coordinate, and the exact denominator. -/

open Matrix
open scoped Matrix BigOperators
namespace Patience.TourBorder
variable {ι : Type*} [Fintype ι]

@[expose] public noncomputable def posMass (w : ι → Bool) (f : ι → ℝ) :=
  ∑ i, if w i then |f i| else 0
@[expose] public noncomputable def negMass (w : ι → Bool) (f : ι → ℝ) :=
  ∑ i, if w i then 0 else |f i|

public theorem splitMass (w : ι → Bool) (f : ι → ℝ) : posMass w f + negMass w f = absMass f := by
  rw [posMass,negMass,absMass,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by cases w i <;> simp

@[expose] public noncomputable def sideMass (q : ℝ) (w : ι → Bool) (f : ι → ℝ)
    (forward : Bool) : Action ι → ℝ
  | none => 2-1/q+negMass w f
  | some (.inl _) => if forward then 1+posMass w f else 1
  | some (.inr (.inl i)) => |f i|
  | some (.inr (.inr _)) => if forward then 1 else 1+posMass w f

omit [Fintype ι] in
private theorem abs_of_margin (w : ι → Bool) (f : ι → ℝ) (h : ∀ i, 1 ≤ signVec w i*f i)
    (i : ι) : signVec w i*f i = |f i| := by
  have hi := h i
  cases hw : w i <;> norm_num [signVec,bitEntry,hw] at hi ⊢
  · rw [abs_of_nonpos (by linarith : f i ≤ 0)]
  · rw [abs_of_nonneg (by linarith : 0 ≤ f i)]

private theorem select_eq (w : ι → Bool) (f : ι → ℝ) (h : ∀ i, 1 ≤ signVec w i*f i) :
    selectSum w f = posMass w f := by
  apply Finset.sum_congr rfl
  intro i _
  have hi := abs_of_margin w f h i
  cases hw : w i <;> norm_num [bitEntry,signVec,hw] at hi ⊢
  exact hi

private theorem sum_eq (w : ι → Bool) (f : ι → ℝ) (h : ∀ i, 1 ≤ signVec w i*f i) :
    (∑ i, f i) = posMass w f - negMass w f := by
  rw [posMass,negMass,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := abs_of_margin w f h i
  cases hw : w i <;> norm_num [bitEntry,signVec,hw] at hi ⊢ <;> linarith

/-- The signed inverse vector of the forward system in three groups. -/
public theorem front_mass (q : ℝ) (w : ι → Bool) (f : ι → ℝ) (h : ∀ i, 1 ≤ signVec w i*f i) :
    borderVector q 1 (selector w) (front w f) = sideMass q w f true := by
  funext i
  rcases i with _|(i|(i|i))
  · simp [borderVector,front,joinThree,Fintype.sum_sum_type,sideMass,select_eq w f h,sum_eq w f h]
    ring
  · simp [borderVector,borderSign,selector,bitEntry,front,joinThree,sideMass,select_eq w f h]; ring
  · have hi := abs_of_margin w f h i
    cases hw : w i <;> norm_num [borderVector,borderSign,selector,bitEntry,front,joinThree,sideMass,
      signVec,hw] at hi ⊢ <;> linarith
  · norm_num [borderVector,borderSign,selector,bitEntry,front,joinThree,sideMass]

/-- The transposed system swaps the two added singleton coordinates. -/
public theorem back_mass (q : ℝ) (v : ι → Bool) (l : ι → ℝ) (h : ∀ i, 1 ≤ signVec v i*l i) :
    borderVector q 1 (selector v) (back v l) = sideMass q v l false := by
  funext i
  rcases i with _|(i|(i|i))
  · simp [borderVector,back,joinThree,Fintype.sum_sum_type,sideMass,select_eq v l h,sum_eq v l h]
    ring
  · norm_num [borderVector,borderSign,selector,bitEntry,back,joinThree,sideMass]
  · have hi := abs_of_margin v l h i
    cases hw : v i <;> norm_num [borderVector,borderSign,selector,bitEntry,back,joinThree,sideMass,
      signVec,hw] at hi ⊢ <;> linarith
  · simp [borderVector,borderSign,selector,bitEntry,back,joinThree,sideMass,select_eq v l h]; ring

public theorem sideMass_sum (q : ℝ) (w : ι → Bool) (f : ι → ℝ) (d : Bool) :
    (∑ i, sideMass q w f d i) = 4-1/q+2*absMass f := by
  have hh := splitMass w f
  unfold absMass at hh ⊢
  cases d <;> simp [sideMass,Fintype.sum_option,Fintype.sum_sum_type] <;> linarith

public theorem sideMass_min (q : ℝ) (hq : 1 ≤ q) (w : ι → Bool) (f : ι → ℝ)
    (h : ∀ i, 1 ≤ signVec w i*f i) (d : Bool) :
    (∀ i, 1 ≤ sideMass q w f d i) ∧ (∃ i, sideMass q w f d i = 1) := by
  have hp : 0 ≤ posMass w f := Finset.sum_nonneg fun i _ => by cases w i <;> simp [abs_nonneg]
  have hn : 0 ≤ negMass w f := Finset.sum_nonneg fun i _ => by cases w i <;> simp [abs_nonneg]
  have hq' : 1/q ≤ 1 := (div_le_iff₀ (zero_lt_one.trans_le hq)).mpr (by simpa)
  refine ⟨?_,?_⟩
  · rintro (_|(i|(i|i)))
    · change 1 ≤ 2-1/q+negMass w f; linarith
    · cases d <;> simp [sideMass,hp]
    · exact (h i).trans_eq (abs_of_margin w f h i)
    · cases d <;> simp [sideMass,hp]
  · cases d
    · exact ⟨some (.inl ()),rfl⟩
    · exact ⟨some (.inr (.inr ())),rfl⟩

public theorem sideMass_quarter (q : ℝ) (hq : 1 ≤ q) (w : ι → Bool) (f : ι → ℝ) (d : Bool) :
    ∃ i, (∑ j, sideMass q w f d j)/4 ≤ sideMass q w f d i := by
  let large : Action ι := if d then some (.inl ()) else some (.inr (.inr ()))
  have hl : sideMass q w f d large = 1+posMass w f := by cases d <;> rfl
  have ht : sideMass q w f d none = 2-1/q+negMass w f := rfl
  have hr : 1/q ≤ 1 := (div_le_iff₀ (zero_lt_one.trans_le hq)).mpr (by simpa)
  by_cases h : sideMass q w f d none ≤ sideMass q w f d large
  · refine ⟨large,?_⟩
    rw [sideMass_sum,hl,← splitMass w f]; rw [ht,hl] at h; linarith
  · refine ⟨none,?_⟩
    rw [sideMass_sum,ht,← splitMass w f]; rw [ht,hl] at h; linarith

end Patience.TourBorder
