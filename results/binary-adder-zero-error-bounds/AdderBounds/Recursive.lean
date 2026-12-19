module

public import AdderBounds.Join
public import AdderBounds.Table

@[expose] public section

/-! # The exact larger-sender maximum recurrence -/

noncomputable section
open Finset
namespace AdderBounds.Recursive
def base : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 1.3204356
  | 3 => 1.5438587
  | 4 => 1.7514200
  | 5 => 1.9057883
  | 6 => 2.0104726
  | 7 => 2.0832866
  | _ => 2.1684421
def L (t : ℕ) : ℝ :=
  if h : t ≤ 8 then base t else
  (univ : Finset (Fin t)).sup' ⟨⟨0,by omega⟩,mem_univ _⟩
    (fun i => (1+L i.val + L (t-1-i.val))/2)
termination_by t
decreasing_by all_goals omega

theorem arbitrary {n m a b : ℕ} (hn : 0<n) (hm : 0<m) (A : Books a n) (B : Books b m)
    (hA : ZeroError A) (hB : ZeroError B) :
    (1+rate A+rate B)/2 ≤ capacity (a+b+1) := by
  obtain ⟨A',ha,_,ea⟩ := repeat_code hn hm A hA
  have hb := repeat_code hm hn B hB
  rw [Nat.mul_comm n m] at hb
  obtain ⟨B',hb,_,eb⟩ := hb
  obtain ⟨C,hc,ec⟩ := combine (Nat.mul_pos hm hn) A' B' ha hb
  rw [←ea,←eb,←ec]
  exact lower_transfer (by positivity) C hc

theorem step (a b : ℕ) : (1+capacity a+capacity b)/2 ≤ capacity (a+b+1) := by
  suffices h : capacity a ≤ 2*capacity (a+b+1) -1 - capacity b by linarith
  apply upper_transfer
  intro n hn A hA
  suffices h : capacity b ≤ 2*capacity (a+b+1) -1 - rate A by linarith
  apply upper_transfer
  intro m hm B hB
  linarith only [arbitrary hn hm A B hA hB]

theorem one : 1 ≤ capacity 1 := by
  let A : Books 1 1 := fun _ => univ
  have he : ZeroError A := by
    refine ⟨fun _ => univ_nonempty,?_⟩
    intro x y h
    funext j
    apply Subtype.ext
    funext i
    apply Fin.ext
    rw [Subsingleton.elim j 0]
    simpa [output] using congrFun h i
  have h := lower_transfer (by decide) A he
  have ht : Real.logb 2 2 = 1 := by
    rw [Real.logb,div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  simpa [rate,A,Word,ht] using h

theorem start {t : ℕ} (ht : t ≤ 8) : base t ≤ capacity t := by
  obtain ⟨h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := table_one
  have h₀ : 0 ≤ capacity 0 := le_csSup (bounded _) (zero_attainable 0)
  have h : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h₀
  · exact one
  · exact h₂.le
  · exact h₃.le
  · exact h₄.le
  · exact h₅.le
  · exact h₆.le
  · exact h₇.le
  · exact h₈.le

theorem all_lower (t : ℕ) : L t ≤ capacity t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [L]
    split
    · exact start (by assumption)
    apply sup'_le
    intro i _
    have h := step i.val (t-1-i.val)
    rw [show i.val+(t-1-i.val)+1=t by omega] at h
    linarith only [h,ih i.val i.isLt,ih (t-1-i.val) (by omega)]

end AdderBounds.Recursive
