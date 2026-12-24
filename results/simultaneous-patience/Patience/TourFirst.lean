module

public import Patience.TourAdjacency

/-! # The first departure from each group
The 0th group departs for 1, group 1 for 2, and every group above 1 first
departs for 1 on its return half of the first stage.
-/

@[expose] public section
namespace Patience.Tour
open Finset
noncomputable section

def firstTarget (g : ℕ) := if g=1 then 2 else 1
def firstTime (g : ℕ) := if g ≤ 1 then g else 2*(g-1)

theorem prefixCount_ge {k a : ℕ} (ha : 0<a) : 2*k ≤ prefixCount k a := by
  cases a with
  | zero => omega
  | succ a =>
    induction a with
    | zero => simp [prefixCount]
    | succ a ih =>
      rw [prefixCount_succ]
      exact (ih (Nat.succ_pos a)).trans (Nat.le_add_right _ _)

theorem firstTarget_valid {k g : ℕ} (hk : 2 ≤ k) (hg : g<k+1) :
    admissibleArrow (k+1) g (firstTarget g) := by
  unfold firstTarget
  split <;> unfold admissibleArrow <;> omega

theorem firstTarget_time (k g : ℕ) :
    timeAt k (phase (k+1) g (firstTarget g)).1 (phase (k+1) g (firstTarget g)).2 =
      firstTime g := by
  simp only [firstTarget,firstTime,phase]
  split_ifs <;> simp_all [timeAt,prefixCount]; omega

theorem firstTime_minimal {k i j : ℕ} (hk : 2 ≤ k) (he : admissibleArrow (k+1) i j) :
    firstTime i ≤ timeAt k (phase (k+1) i j).1 (phase (k+1) i j).2 := by
  have hp := phase_admissible he
  obtain ⟨hi,hj,hij⟩ := he
  let a := (phase (k+1) i j).1
  by_cases hstage : a=1
  · change (phase (k+1) i j).1 = 1 at hstage
    simp only [phase] at hstage ⊢
    unfold firstTime timeAt
    split_ifs at * <;> simp_all [prefixCount] <;> omega
  · have hapos : 0 < a := hp.1
    have hge := prefixCount_ge (k:=k) (a:=a-1) (by omega)
    change firstTime i ≤ prefixCount k (a-1) + _
    unfold firstTime
    split <;> omega

/-- The least time among all departures from a group is attained by its
announced first target. -/
theorem first_departure {k : ℕ} (hk : 2 ≤ k) (g : Fin (k+1)) :
    ∃ t : Fin (length k), ((orderedArrows k) t).1 = ((g : ℕ),firstTarget g) ∧
      (t : ℕ) = firstTime g ∧ ∀ u : Fin (length k), ((orderedArrows k) u).1.1 = g → t ≤ u := by
  let e := (⟨((g:ℕ),firstTarget g), firstTarget_valid hk g.isLt⟩ :
    {e : ℕ × ℕ // admissibleArrow (k+1) e.1 e.2})
  let t := (orderedArrows k).symm e
  have ht : (t:ℕ) = firstTime g := (arrow_time k e).trans (firstTarget_time k g)
  refine ⟨t,by simp [t,e],ht,?_⟩
  intro u hu
  have he := (orderedArrows k u).2
  have htime := firstTime_minimal hk he
  rw [← arrow_time k (orderedArrows k u), Equiv.symm_apply_apply, hu] at htime
  exact Fin.le_def.mpr (ht ▸ htime)

end
end Patience.Tour
