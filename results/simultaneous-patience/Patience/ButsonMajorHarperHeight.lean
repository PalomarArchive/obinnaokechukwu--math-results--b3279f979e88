module
public import Patience.ButsonMajorHarperZeroResidue
public import Mathlib.Data.Finset.Card

/-! # Height selection for the ordinary explicit-formula rectangle

The horizontal sides can be chosen inside (T,T+1) and separated
from all nearby ordinates by the inverse of three times one plus
their actual finite cardinality. No quantitative zero count is
assumed or asserted in making this choice. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Set
noncomputable section

theorem smoothHarperHeight_separated {ι : Type*} (S : Finset ι) (v : ι→ℝ) (T : ℝ) :
    ∃ H : ℝ, T<H ∧ H<T+1 ∧ ∀ w∈S,
      1/(3*((S.card:ℝ)+2)) ≤ |H-v w| := by
  classical
  let d : ℝ := (S.card:ℝ)+2
  have hd : 0<d := by unfold d; positivity
  let P := Finset.range (S.card+1)
  let A (j : ℕ) := T+((j:ℝ)+1)/d
  have hWindow (j : ℕ) (hj : j∈P) : T<A j ∧ A j<T+1 := by
    have hj' : j≤S.card := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hj'' : (j:ℝ)≤S.card := by exact_mod_cast hj'
    unfold A
    constructor
    · linarith [div_pos (show 0<(j:ℝ)+1 by positivity) hd]
    · have h := (div_lt_one hd).mpr (show (j:ℝ)+1<d by unfold d; linarith)
      linarith
  by_contra! h
  have hx : ∀ j : ℕ, j∈P → ∃ w, w∈S ∧ |A j-v w|<1/(3*d) :=
    fun j hj => h (A j) (hWindow j hj).1 (hWindow j hj).2
  let f (j : ℕ) : ι := if hj : j∈P then Classical.choose (hx j hj) else
    Classical.choose (hx 0 (Finset.mem_range.mpr (by omega)))
  have hf (j : ℕ) (hj : j∈P) : f j∈S ∧ |A j-v (f j)|<1/(3*d) := by
    simpa only [f,dite_eq_left hj] using Classical.choose_spec (hx j hj)
  have hfi : (P:Set ℕ).InjOn f := by
    intro i hi j hj he
    have hi' := (hf i hi).2
    have hj' := (hf j hj).2
    rw [he] at hi'
    have hNear : |A i-A j|<2/(3*d) := by
      have hh := abs_sub_le (A i) (v (f j)) (A j)
      rw [abs_sub_comm (v (f j)) (A j)] at hh
      have he2 : 2/(3*d)=1/(3*d)+1/(3*d) := by ring
      rw [he2]
      exact hh.trans_lt (add_lt_add hi' hj')
    by_contra hn
    have hIn : 1≤|(i:ℝ)-(j:ℝ)| := by
      rcases lt_or_gt_of_ne hn with h | h
      · have hdif : (i:ℝ)+1≤(j:ℝ) := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hdif : (j:ℝ)+1≤(i:ℝ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hDiff : A i-A j=((i:ℝ)-(j:ℝ))/d := by unfold A; ring
    rw [hDiff,abs_div,abs_of_pos hd] at hNear
    rw [show 2/(3*d)=(2/3)/d by ring] at hNear
    have hC := (div_lt_div_iff_of_pos_right hd).mp hNear
    linarith
  have hcard := Finset.card_le_card_of_injOn f (fun j hj => (hf j hj).1) hfi
  unfold P at hcard
  rw [Finset.card_range] at hcard
  omega

end
end Patience.Sharp
