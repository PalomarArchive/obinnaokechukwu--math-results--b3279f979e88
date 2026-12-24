module

public import Patience.TourGrid

/-! # Computing entries without enumerating the tour
The physical matrix has an entry evaluator that uses only the indices,
the arithmetic successor of the group arrow and at most two sign entries. -/

@[expose] public section
namespace Patience.Tour
open Matrix
noncomputable section

def targetColumn (i j : ℕ) := if j < i then j+1 else j

theorem label_column (k : ℕ) (t : Fin (length k)) :
    (col k t : ℕ) = targetColumn (orderedArrows k t).1.1 (orderedArrows k t).1.2 := by
  let e := orderedArrows k t
  change (if e.1.2 < e.1.1 then e.1.2 else e.1.2-1)+1 = targetColumn e.1.1 e.1.2
  have hn := e.2.2.2
  unfold targetColumn
  split <;> omega

theorem advance_some_time {k i j n : ℕ} (h : admissibleArrow (k+1) i j)
    (hs : successorTarget (k+1) i j = some n) :
    timeAt k (phase (k+1) j n).1 (phase (k+1) j n).2 =
      timeAt k (phase (k+1) i j).1 (phase (k+1) i j).2 + 1 := by
  have he := successor_correct h
  have ha := advance_time (phase_admissible h)
  rw [hs] at he
  simpa [he] using ha

theorem final_arrow_time {k i j : ℕ} (h : admissibleArrow (k+1) i j)
    (hs : successorTarget (k+1) i j = none) :
    length k = timeAt k (phase (k+1) i j).1 (phase (k+1) i j).2 + 1 := by
  have he := successor_correct h
  have ha := advance_time (phase_admissible h)
  rw [hs] at he
  simpa [he] using ha

def signAt {k : ℕ} (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (i : Fin (k+1)) (c : ℕ) := if hc : c < k+1 then H i ⟨c,hc⟩ else 0

/-- Finite evaluator. The two matrix uses are the two requested sign entries. -/
def query {k : ℕ} (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (q : ℝ) (x y : Fin (k+1) × Fin (k+1)) : ℝ :=
  if x.2=y.2 then (if x=y then 1 else 0)
  else match successorTarget (k+1) y.2 x.2 with
    | none => 0
    | some n => q/2 * (1 - signAt H x.1 (targetColumn x.2 n) *
                           signAt H y.1 (targetColumn y.2 x.2))

theorem query_eq_grid_main {k : ℕ} (H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (hg : Hᵀ * H = ((k+1 : ℕ) : ℝ) • 1) (hc : ∀ i, H i 0 = 1)
    (q : ℝ) (x y : Fin (k+1) × Fin (k+1)) :
    let b := q*((k+1 : ℕ) : ℝ)/2
    ((gridFrame H hg).main b (constantBlock k b)) x y = query H q x y := by
  dsimp only
  by_cases hxy : x.2=y.2
  · rw [main_away H hg hc _ (fun _ h => fires_ne h hxy)]
    simp [query,hxy,Matrix.one_apply]
  · have ha : admissibleArrow (k+1) y.2 x.2 :=
      ⟨y.2.isLt,x.2.isLt,fun h => hxy (Fin.ext h.symm)⟩
    let e : {e : ℕ×ℕ // admissibleArrow (k+1) e.1 e.2} := ⟨(y.2,x.2),ha⟩
    let t := (orderedArrows k).symm e
    have et : orderedArrows k t = e := Equiv.apply_symm_apply _ _
    have gt : grp k t = y.2 := Fin.ext (by rw [grp,labels_departure,et])
    have ct : (col k t : ℕ) = targetColumn y.2 x.2 := by rw [label_column,et]
    cases hs : successorTarget (k+1) y.2 x.2 with
    | none =>
      have hf := final_arrow_time ha hs
      have ht := arrow_time k e
      change (t:ℕ) = timeAt k (phase (k+1) y.2 x.2).1 (phase (k+1) y.2 x.2).2 at ht
      have hnof (z : Fin (length k) × Fin (length k)) : ¬fires x.2 y.2 z := by
        rintro ⟨hstep,hg₁,hg₂⟩
        have hsame : orderedArrows k z.1 = e := by
          apply Subtype.ext
          refine Prod.ext (congrArg Fin.val hg₂) ?_
          rw [← next_departure z.1 z.2 hstep]
          exact congrArg Fin.val hg₁.symm
        have heq := (orderedArrows k).injective (hsame.trans et.symm)
        have := z.2.isLt
        omega
      rw [main_away H hg hc _ hnof]
      simp [query,hxy,hs,show x ≠ y from fun he => hxy (congrArg Prod.snd he)]
    | some n =>
      let f : {e : ℕ×ℕ // admissibleArrow (k+1) e.1 e.2} :=
        ⟨(x.2,n),valid_successor ha hs⟩
      let u := (orderedArrows k).symm f
      have ef : orderedArrows k u = f := Equiv.apply_symm_apply _ _
      have gu : grp k u = x.2 := Fin.ext (by rw [grp,labels_departure,ef])
      have cu : (col k u : ℕ) = targetColumn x.2 n := by rw [label_column,ef]
      have ht : (u:ℕ) = (t:ℕ)+1 := (arrow_time k f).trans ((advance_some_time ha hs).trans (by rw [arrow_time k e]))
      have hfire : fires x.2 y.2 (t,u) := ⟨ht,gu.symm,gt⟩
      rw [main_at_transition H hg hc _ hfire]
      simp only [query,ite_eq_right hxy,hs,←cu,←ct,signAt,dite_eq_left,Fin.isLt]
      congr 1
      field_simp
end
end Patience.Tour
