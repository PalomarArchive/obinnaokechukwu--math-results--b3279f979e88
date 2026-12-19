module

public import AdderBounds.Orders
public import AdderBounds.Second

@[expose] public section

/-! # Separate losses for the opposite histories -/

noncomputable section
open Real Finset
namespace AdderBounds.Residual
open Spin Scalar
def loss (x : ℝ) := max 0 (k-x)
def coef : ℝ := 0.013/1.16
variable {n : ℕ} (P Q : Law (Bits n))
def early (P : Law (Bits n)) (σ : Equiv.Perm (Fin n)) :=
  ∑ i, loss (step P ((earlier i).image σ) (σ i))
def late (P : Law (Bits n)) (σ : Equiv.Perm (Fin n)) :=
  ∑ i, loss (step P ((later i).image σ) (σ i))

theorem loss_nonneg (x : ℝ) : 0 ≤ loss x := le_max_left _ _
theorem coef_nonneg : 0 ≤ coef := by norm_num [coef]

private theorem separated {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    loss a + loss b ≤ max 0 (1+k-(a+b)) := by
  unfold loss
  have h₁ : 0 ≤ max 0 (1+k-(a+b)) := le_max_left _ _
  have h₂ : 1+k-(a+b) ≤ max 0 (1+k-(a+b)) := le_max_right _ _
  rcases le_total (k-a) 0 with e|e
  · rw [max_eq_left e,zero_add,max_le_iff]
    exact ⟨h₁,by linarith only [h₂,ha]⟩
  rw [max_eq_right e]
  rcases le_total (k-b) 0 with f|f
  · rw [max_eq_left f,add_zero]; linarith only [h₂,hb]
  rw [max_eq_right f]
  linarith only [h₁,h₂,ha,hb,show k ≤ 1 by norm_num [k]]

private theorem stronger {a b z : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hz : ∀ u ∈ Set.Ioo (0:ℝ) 1,
      2*(scaleFactor field u*(a+b)+intercept field u) ≤ z) :
    2*(scaleFactor field atSpin*(a+b)+intercept field atSpin +
      (0.013*log 2)*(loss a + loss b)) ≤ z := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  have hs := mul_le_mul_of_nonneg_left (separated ha hb) (by positivity : 0 ≤ (0.013*log 2))
  rcases le_total (1+k-(a+b)) 0 with h|h
  · rw [max_eq_left h] at hs
    linarith only [hs,hz atSpin point_ok]
  rw [max_eq_right h] at hs
  have hl : 0.013*log 2 ≤ scaleFactor field atSpin - scaleFactor field Second.atPoint := by
    unfold scaleFactor
    linarith only [mul_le_mul_of_nonneg_right Second.slopes.2.1.le ht.le]
  have h' := mul_le_mul_of_nonneg_right hl h
  linarith only [hs,h',Second.change,hz Second.atPoint Second.ok]

private def reward (i : Fin n) (v : ℝ) := P.mean (fun x => Q.mean fun y =>
    top field v (P.front i x) (Q.back i y))

private theorem one (i : Fin n) :
    2*(scaleFactor field atSpin * (step P (earlier i) i + step Q (later i) i) +
      intercept field atSpin + (0.013*log 2)*(loss (step P (earlier i) i)+loss (step Q (later i) i))) ≤
      (reward P Q i (-field)+reward P Q i field)*log 2 := by
  refine stronger (step_mem P _ i).2 (step_mem Q _ i).2 ?_
  intro u hu
  have h := P.le (fun x => Q.le (fun y => point field_ok hu (P.front i x) (Q.back i y)))
  simpa only [Law.add,Law.mul,Law.smul,Law.const,first_step,last_step,reward] using h

private theorem scaled (hi : Set.InjOn (letterMap plus) (P.support Q)) :
    scaleFactor field atSpin*(P.entropy+Q.entropy) + n*intercept field atSpin +
    0.013*log 2*((∑ i, loss (step P (earlier i) i))+(∑ i, loss (step Q (later i) i))) ≤
    n*log (2+exp (L field)) := by
  have h₁ := P.local_bound Q plus (weight field) (top field (-field)) hi
    (fun U V => by obtain ⟨T,hT⟩ := (plus_max U V (abs_small field_ok)).1; exact ⟨T,hT.ge⟩)
  have h₂ := P.local_bound Q minus (weight field) (top field field) (flip_inj P Q hi)
    (fun U V => by obtain ⟨T,hT⟩ := (minus_max U V (abs_small field_ok)).1; exact ⟨T,hT.ge⟩)
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  have he := mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) ht.le
  rw [partition field] at he
  simp only [logb,add_mul,mul_assoc,div_mul_cancel₀ _ ht.ne'] at he
  have hc := P.chain Q
  simp only [sum_add_distrib,first_step,last_step] at hc
  have hs := sum_le_sum (s:=univ) fun i _ => one P Q i
  simp only [← mul_sum,←sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,hc,reward] at hs
  linarith only [hs,he]

private theorem standard (hi : Set.InjOn (letterMap plus) (P.support Q)) :
    P.entropy + Q.entropy +
    coef*((∑ i, loss (step P (earlier i) i))+(∑ i, loss (step Q (later i) i))) ≤
    n*1.4601495 := by
  have hp := scale_pos field_ok point_ok
  have hcut : cut field atSpin ≤ 1.4601495 := rate_bounds.2.le.trans (by norm_num)
  rw [cut,div_le_iff₀ hp] at hcut
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  have hl : scaleFactor field atSpin * coef ≤ 0.013*log 2 := by
    unfold scaleFactor coef
    linarith only [mul_le_mul_of_nonneg_right Second.slopes.2.2.le ht.le]
  have hh (X : Law (Bits n)) (s : Fin n → Finset (Fin n)) :
      0 ≤ ∑ i, loss (step X (s i) i) := sum_nonneg fun i _ => loss_nonneg _
  have e := mul_le_mul_of_nonneg_right hl (add_nonneg (hh P earlier) (hh Q later))
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [e,scaled P Q hi,mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg n)]

theorem budget (hi : Set.InjOn (letterMap plus) (P.support Q)) (σ : Equiv.Perm (Fin n)) :
    P.entropy + Q.entropy + coef * (early P σ + late Q σ) ≤ n * 1.4601495 := by
  simpa only [reindex_entropy,reindex_step,early,late] using
    standard _ _ (reindex_inj P Q σ hi)
end AdderBounds.Residual
