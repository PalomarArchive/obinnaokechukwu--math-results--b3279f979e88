module

public import Patience.TourIndex

/-! # Consecutive labels are consecutive arrows
The prefix count identifies the finite-sigma enumeration with increasing stage
and offset. In particular, the supporting groups at times i and i+1 give
exactly arrow i, and cannot be equal or recur as an ordered pair. -/

@[expose] public section
namespace Patience.Tour
open Finset
noncomputable section

def prefixCount (k a : ℕ) := ∑ i ∈ range a, 2*(k-i)
def timeAt (k a t : ℕ) := prefixCount k (a-1) + t

theorem prefixCount_succ (k a : ℕ) :
    prefixCount k (a+1) = prefixCount k a + 2*(k-a) := sum_range_succ _ _

theorem length_eq_prefix (k : ℕ) : length k = prefixCount k k :=
  Fin.sum_univ_eq_sum_range (fun i => 2*(k-i)) k

theorem arrow_time (k : ℕ) (e : {e : ℕ × ℕ // admissibleArrow (k+1) e.1 e.2}) :
    ((orderedArrows k).symm e : ℕ) =
      timeAt k (phase (k+1) e.1.1 e.1.2).1 (phase (k+1) e.1.1 e.1.2).2 := by
  change (finSigmaFinEquiv _ : ℕ) = _
  rw [finSigmaFinEquiv_apply]
  apply congrArg (· + _)
  apply Fin.sum_univ_eq_sum_range (fun i => 2*(k-i))

theorem advance_time {k a t : ℕ} (h : admissiblePhase (k+1) a t) :
    (match advance (k+1) a t with
    | some (c,u) => timeAt k c u
    | none => length k) = timeAt k a t + 1 := by
  obtain ⟨ha,har,ht⟩ := h
  cases a with
  | zero => omega
  | succ a =>
    simp only [advance]
    split_ifs with h1 h2
    · rfl
    · simp only [timeAt, Nat.add_sub_cancel, prefixCount_succ]
      omega
    · have hk : a+1 = k := by omega
      rw [length_eq_prefix, ← hk]
      simp only [timeAt, Nat.add_sub_cancel, prefixCount_succ]
      omega

theorem valid_successor {r i j k : ℕ} (h : admissibleArrow r i j)
    (hnext : successorTarget r i j = some k) : admissibleArrow r j k := by
  obtain ⟨hi,hj,hij⟩ := h
  simp only [successorTarget,wrap] at hnext
  split_ifs at hnext <;> simp_all [admissibleArrow] <;> omega

theorem next_departure {k : ℕ} (t u : Fin (length k)) (htu : (u : ℕ) = (t : ℕ)+1) :
    ((orderedArrows k) u).1.1 = ((orderedArrows k) t).1.2 := by
  let e := orderedArrows k t
  let p := phase (k+1) e.1.1 e.1.2
  have ht : timeAt k p.1 p.2 = t := by simpa [e,p] using (arrow_time k e).symm
  have hn := successor_correct e.2
  have hadv := advance_time (phase_admissible e.2)
  cases he : successorTarget (k+1) e.1.1 e.1.2 with
  | none =>
    rw [he] at hn
    rw [hn] at hadv
    change length k = timeAt k p.1 p.2 + 1 at hadv
    have := u.isLt
    omega
  | some x =>
    let f : {e : ℕ × ℕ // admissibleArrow (k+1) e.1 e.2} :=
      ⟨(e.1.2,x), valid_successor e.2 he⟩
    rw [he] at hn
    rw [hn] at hadv
    change timeAt k (phase (k+1) f.1.1 f.1.2).1 (phase (k+1) f.1.1 f.1.2).2 =
      timeAt k p.1 p.2 + 1 at hadv
    have hf : (orderedArrows k).symm f = u := by
      apply Fin.ext
      rw [arrow_time, hadv, ht, htu]
    rw [← hf, Equiv.apply_symm_apply]

/-- Consecutive supporting groups form a nonloop. -/
theorem next_groups_ne {k : ℕ} (t u : Fin (length k)) (htu : (u : ℕ) = (t : ℕ)+1) :
    (labels k (.inl t)).2 ≠ (labels k (.inl u)).2 := by
  intro h
  have he := congrArg Fin.val h
  rw [labels_departure, labels_departure, next_departure t u htu] at he
  exact ((orderedArrows k t).2.2.2) he

/-- Every physical off-diagonal transfer block is used at most once. -/
theorem next_groups_injective {k : ℕ} {t u v w : Fin (length k)}
    (htu : (u : ℕ) = (t : ℕ)+1) (hvw : (w : ℕ) = (v : ℕ)+1)
    (hsrc : (labels k (.inl t)).2 = (labels k (.inl v)).2)
    (hdst : (labels k (.inl u)).2 = (labels k (.inl w)).2) : t = v := by
  apply (orderedArrows k).injective
  apply Subtype.ext
  refine Prod.ext (congrArg Fin.val hsrc) ?_
  simpa only [labels_departure, next_departure t u htu, next_departure v w hvw]
    using congrArg Fin.val hdst

end
end Patience.Tour
