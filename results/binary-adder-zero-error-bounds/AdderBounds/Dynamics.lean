module

public import AdderBounds.Permutation

@[expose] public section

/-! # Discrete evolution at each fixed number of free positions -/

noncomputable section
open Real Finset
namespace AdderBounds.Residual
open Spin
variable {n : ℕ} (P Q : Law (Bits n))
def known (n m : ℕ) := univ.filter (fun i : Fin n => i.val < n-m)
def T (m : ℕ) := (orders n).mean (fun σ =>
    rem P ((known n m).image σ) + rem Q ((known n m).image σ))
def Dynamics (n : ℕ) (t d : ℕ → ℝ) : Prop :=
  t 0 = 0 ∧ d 0 = 0 ∧ Monotone d ∧ ∀ m : ℕ, 0 < m → m ≤ n →
    let U := t m - t (m-1)
    let D := d m - d (m-1)
    2*k-D ≤ U ∧ t m / m ≤ (U+1)/2 ∧ t m / m ≤ (1-k/2)*U + k^2/2 + (1-k)/2*D

@[simp] theorem rem_empty : rem P ∅ = P.entropy := by
  have e (x : Bits n) : (P.push (mask ∅)).p (mask ∅ x) = 1 := by simp [Law.push,mask_eq,P.total]
  rw [rem,Law.entropy,Law.entropy,Law.push_mean]
  simp only [e,Real.logb_one,neg_zero,Law.const,sub_zero]

@[simp] theorem rem_full : rem P univ = 0 := by
  have e : mask (univ:Finset (Fin n)) = id := by funext x i; simp [mask]
  rw [rem,e,Law.push_id,sub_self]

theorem initial : T P Q n = P.entropy + Q.entropy := by
  have e : known n n = ∅ := by simp [known]
  simp only [T,e,image_empty,rem_empty,Law.const]

theorem terminal : T P Q 0 = 0 := by
  have e : known n 0 = univ := by ext j; simp [known]
  have h (σ : Perm n) : univ.image σ = univ := by
    ext z; simp
  simp only [T,e,h,rem_full,add_zero,Law.const]

variable {m : ℕ} (hm : m ≤ n) (i : Fin n) (hi : i.val = n-m)
include hi in
private theorem start : known n m = earlier i := by
  unfold known earlier
  simp only [Fin.lt_def,hi]

include hm hi in
private theorem next : known n (m-1) = insert i (earlier i) := by
  ext j
  simp only [known,earlier,mem_insert,mem_filter,mem_univ,true_and,Fin.lt_def,Fin.ext_iff]
  omega

include hm hi in
theorem increment : T P Q m - T P Q (m-1) = localMean P Q (fun a b => a+b) i := by
  unfold T localMean
  rw [←Law.sub]
  apply Law.congr
  intro σ _
  dsimp only [obs,step]
  rw [start i hi,next hm i hi,image_insert]
  ring

private theorem at_order (h : Set.InjOn (letterMap plus) (P.support Q)) (σ : Perm n) :
    rem P ((earlier i).image σ) + rem Q ((earlier i).image σ) ≤
      ∑ j ∈ Ici i, (obs P σ i j + obs Q σ i j - obs P σ i j * obs Q σ i j / 2) := by
  have hr := residual P Q ((earlier i).image σ) h
  rw [←Equiv.sum_comp σ (fun j => step P ((earlier i).image σ) j + step Q ((earlier i).image σ) j -
      step P ((earlier i).image σ) j*step Q ((earlier i).image σ) j/2)] at hr
  refine hr.trans (le_of_eq ?_)
  symm
  refine sum_subset (subset_univ _) ?_
  intro j _ hj
  have e : σ j ∈ (earlier i).image σ :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,not_le.mp (mt mem_Ici.mpr hj)⟩)
  simp [obs,step_zero P _ e,step_zero Q _ e]

include hm hi in
theorem suffix (h : Set.InjOn (letterMap plus) (P.support Q)) :
    T P Q m / m ≤ localMean P Q (fun a b => a+b-a*b/2) i := by
  have hp : 0 < m := by omega
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp),mul_comm,T,start i hi]
  have e := (orders n).le (at_order P Q i h)
  rw [exchange P Q (fun a b => a+b-a*b/2) i,hi,Nat.sub_sub_self hm] at e
  exact e

private theorem low (a b : ℝ) : 2*k-(loss a + loss b) ≤ a+b :=
  by unfold loss; linarith only [le_max_right 0 (k-a),le_max_right 0 (k-b)]
private theorem first {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) : a+b-a*b/2 ≤ (a+b+1)/2 :=
  by linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

private theorem second {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    a+b-a*b/2 ≤ (1-k/2)*(a+b)+k^2/2+(1-k)/2*(loss a + loss b) := by
  have hk : 0 ≤ 1-k := by norm_num [k]
  have ea := mul_nonneg hk (loss_nonneg a)
  have eb := mul_nonneg hk (loss_nonneg b)
  rcases le_total a k with x|x <;> rcases le_total b k with y|y
  · linarith only [ea,eb,mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y)]
  · have e : k-a ≤ loss a := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_left e hk,eb,
      mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr hb)]
  · have e : k-b ≤ loss b := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_left e hk,ea,
      mul_nonneg (sub_nonneg.mpr y) (sub_nonneg.mpr ha)]
  · linarith only [ea,eb,mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y)]

theorem evolution (hinj : Set.InjOn (letterMap plus) (P.support Q)) :
    Dynamics n (T P Q) (spent P Q) := by
  refine ⟨terminal P Q,spent_zero P Q,spent_mono P Q,?_⟩
  intro m hpos hm
  let i : Fin n := ⟨n-m,by omega⟩
  have hi : i.val = n-m := rfl
  dsimp only
  rw [increment P Q hm i hi,accumulate P Q hm i hi,add_sub_cancel_left]
  have ha (X : Law (Bits n)) (σ : Perm n) : obs X σ i i ≤ 1 := (step_mem X _ _).2
  have h := suffix P Q hm i hi hinj
  refine ⟨?_,h.trans ?_,h.trans ?_⟩
  · simpa only [due,localMean,Law.sub,Law.const] using
      (orders n).le fun σ => low (obs P σ i i) (obs Q σ i i)
  · simpa only [localMean,Law.div,Law.add,Law.const] using
      (orders n).le fun σ => first (ha P σ) (ha Q σ)
  · simpa only [due,localMean,Law.add,Law.smul,Law.const] using
      (orders n).le fun σ => second (ha P σ) (ha Q σ)

end AdderBounds.Residual
