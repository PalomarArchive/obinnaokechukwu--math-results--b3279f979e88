module

public import AdderBounds.Rectangle

@[expose] public section

/-! # True binomial slopes and ranks, full Lemma 7 -/

noncomputable section
open Finset Real
namespace AdderBounds.Rank
def ratio (t j : ℕ) := logb 2 (((j:ℝ)+1) * ((↑(t-j):ℝ)+1) / (j * (↑(t-j):ℝ)))
def wt (t j : ℕ) := logb 2 (binMass t j)
def weight (l m : ℕ) (x : Fin (l+1) × Fin (m+1)) := wt (l+m) (x.1.val+x.2.val)
variable {t l m j : ℕ}

private theorem least (ht : 2 ≤ t) :
    IsLeast {v : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j < t ∧ v = ratio t j} (curvature t) := by
  classical
  let S := (Ico 1 t).image (ratio t)
  have hn : S.Nonempty := ⟨_,mem_image_of_mem _ (mem_Ico.mpr ⟨le_rfl,show 1 < t by omega⟩)⟩
  have hs : {v : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j < t ∧ v = ratio t j} = ↑S := by
    ext v
    simp [S,eq_comm,and_assoc]
  change IsLeast _ (sInf {v : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j < t ∧ v = ratio t j})
  rw [hs,(S.isLeast_min' hn).csInf_eq]
  exact S.isLeast_min' hn

theorem curvature_pos (ht : 2 ≤ t) : 0 < curvature t := by
  obtain ⟨j,hj,hjt,e⟩ := (least ht).1
  rw [e,ratio]
  apply logb_pos (by norm_num)
  have hjp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have htp : 0 < (↑(t-j):ℝ) := by exact_mod_cast (show 0 < t-j by omega)
  rw [one_lt_div (by positivity)]
  linarith

theorem cStar_pos (ht : 2 ≤ t) : 0 < cStar t := gain_pos _ (curvature_pos ht)

private theorem slope (hj : j < t) :
    wt t (j+1) - wt t j = logb 2 (↑(t-j):ℝ) - logb 2 ((j:ℝ)+1) := by
  have h : binMass t (j+1) * ((j:ℝ)+1) = binMass t j * ↑(t-j) := by
    unfold binMass
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    congr 1
    exact_mod_cast Nat.choose_succ_right_eq t j
  have hbin (k : ℕ) (hk : k ≤ t) : 0 < binMass t k := by
    have := Nat.choose_pos hk
    unfold binMass
    positivity
  have hp : 0 < t-j := by omega
  have H := congrArg (logb 2) h
  rw [logb_mul (hbin (j+1) hj).ne' (by positivity),
      logb_mul (hbin j hj.le).ne' (by positivity)] at H
  unfold wt
  linarith

theorem slope_drop (hj : j+2 ≤ t) :
    (wt t (j+1) - wt t j) - (wt t (j+2) - wt t (j+1)) = ratio t (j+1) := by
  have h : 0 < t-(j+1) := by omega
  rw [slope (by omega),slope (by omega),ratio,show t-j = t-(j+1)+1 by omega]
  push_cast
  rw [logb_div (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity)]
  ring

private theorem gap {i j : ℕ} (hij : i < j) (hj : j < t) :
    curvature t ≤ (wt t (i+1) - wt t i) - (wt t (j+1) - wt t j) := by
  have ht : 2 ≤ t := by omega
  have h (k : ℕ) (hk : k+2 ≤ t) :
      curvature t ≤ (wt t (k+1) - wt t k) - (wt t (k+2) - wt t (k+1)) := by
    rw [slope_drop hk]
    exact (least ht).2 ⟨k+1, by omega, by omega, rfl⟩
  induction j, hij using Nat.le_induction with
  | base => exact h i hj
  | succ j _ ih => linarith only [ih (by omega),h j hj,curvature_pos ht]

private theorem rect {a b x y : ℕ} (ha : a < b) (hx : x < y) (ht : b+y ≤ t) :
    curvature t ≤ wt t (a+y) + wt t (b+x) - wt t (a+x) - wt t (b+y) := by
  have h (z : ℕ) (hz : b+z < t) :=
    gap (show a+z < b+z by omega) hz
  induction y, hx using Nat.le_induction with
  | base =>
    simp only [Nat.succ_eq_add_one,← Nat.add_assoc]
    linarith only [h x (by omega)]
  | succ y _ ih =>
    simp only [← Nat.add_assoc]
    linarith only [h y (by omega),ih (by omega),curvature_pos (t:=t) (by omega)]

theorem bin_curved (_ht : 2 ≤ l+m) : Curved (curvature (l+m)) (weight l m) := by
  intro a a' b b' ha hb
  exact rect (t:=l+m) (show a.val < a'.val from ha) (show b.val < b'.val from hb) (by omega)

theorem bin_gain (ht : 2 ≤ l+m) (P : Law (Fin (l+1))) (Q : Law (Fin (m+1))) :
    ∃ T : Plan P Q, P.entropy + Q.entropy + (P.prod Q).mean (weight l m) +
      cStar (l+m) * tau P * tau Q ≤ T.reward (weight l m) :=
  rank_gain P Q (curvature_pos ht).le (bin_curved ht)

end AdderBounds.Rank
