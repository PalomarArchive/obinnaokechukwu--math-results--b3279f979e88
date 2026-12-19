module

public import AdderBounds.Budget

@[expose] public section

/-! # Reversal and exchangeability of the unrevealed positions -/

noncomputable section
open Real Finset
namespace AdderBounds.Residual
open Spin
variable {n : ℕ} (P Q : Law (Bits n))
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def orders (n : ℕ) : Law (Perm n) := Law.uniform _
def obs (P : Law (Bits n)) (σ : Perm n) (i j : Fin n) :=
  step P ((earlier i).image σ) (σ j)
def localMean (P Q : Law (Bits n)) (f : ℝ → ℝ → ℝ) (i : Fin n) :=
  (orders n).mean (fun σ => f (obs P σ i i) (obs Q σ i i))
def due (i : Fin n) := localMean P Q (fun a b => loss a + loss b) i
def free (n m : ℕ) := univ.filter (fun i : Fin n => n-m ≤ i.val)
def spent (m : ℕ) := ∑ i ∈ free n m, due P Q i

private theorem reversal (σ : Perm n) : late P (σ * Fin.revPerm) = early P σ := by
  unfold late early
  rw [← Equiv.sum_comp Fin.revPerm (fun i => loss (step P
    ((later i).image (σ * Fin.revPerm : Perm n)) ((σ * Fin.revPerm : Perm n) i)))]
  refine sum_congr rfl fun i _ => ?_
  have h : (later (Fin.revPerm i)).image (σ * Fin.revPerm : Perm n) = (earlier i).image σ := by
    ext z
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      refine ⟨j.rev,?_,rfl⟩
      simp only [later,mem_filter,mem_univ,true_and] at hj
      simp only [earlier,mem_filter,mem_univ,true_and]
      exact Fin.rev_lt_rev.mp (by simpa using hj)
    · rintro ⟨j,hj,rfl⟩
      refine ⟨j.rev,?_,?_⟩
      · exact mem_filter.mpr ⟨mem_univ _,Fin.rev_lt_rev.mpr (mem_filter.mp hj).2⟩
      · change σ j.rev.rev = σ j; simp
  rw [h]
  change loss (step P _ (σ i.rev.rev)) = _
  simp

theorem penalized (hi : Set.InjOn (letterMap plus) (P.support Q)) :
    P.entropy + Q.entropy + coef * spent P Q n ≤ n * 1.4601495 := by
  have h : (orders n).mean (late Q) = (orders n).mean (early Q) := by
    unfold orders
    rw [←Law.uniform_equiv (Equiv.mulRight Fin.revPerm) (late Q)]
    apply Law.congr
    intro σ _
    exact reversal Q σ
  have e : spent P Q n = (orders n).mean (early P) + (orders n).mean (early Q) := by
    have hf : free n n = univ := by simp [free]
    unfold spent
    rw [hf]
    unfold early
    simp only [due,localMean,obs,Law.mean_sum,Law.add,sum_add_distrib]
  have he := (orders n).le (budget P Q hi)
  rw [Law.add,Law.const,Law.smul,Law.add,h,←e,Law.const] at he
  exact he

theorem due_nonneg (i : Fin n) : 0 ≤ due P Q i :=
  ((orders n).const 0).symm.le.trans ((orders n).le fun σ =>
    add_nonneg (loss_nonneg (obs P σ i i)) (loss_nonneg (obs Q σ i i)))

theorem spent_mono : Monotone (spent P Q) := by
  intro a b h
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => due_nonneg P Q i)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,le_trans (Nat.sub_le_sub_left h n) (mem_filter.mp hi).2⟩

@[simp] theorem spent_zero : spent P Q 0 = 0 := by
  have h : free n 0 = ∅ := by ext i; simp [free,i.isLt]
  simp [spent,h]

theorem accumulate {m : ℕ} (hm : m ≤ n) (i : Fin n) (hi : i.val = n-m) :
    spent P Q m = spent P Q (m-1) + due P Q i := by
  have hf : free n m = insert i (free n (m-1)) := by
    ext j; simp only [free,mem_filter,mem_insert,mem_univ,true_and,Fin.ext_iff]; omega
  have he : i ∉ free n (m-1) := by simp only [free,mem_filter,mem_univ,true_and]; omega
  rw [spent,spent,hf,sum_insert he,add_comm]

private theorem swap (σ : Perm n) {i j : Fin n} (hij : i ≤ j) :
    obs P (σ * Equiv.swap i j) i i = obs P σ i j := by
  have h : (earlier i).image (σ * Equiv.swap i j) = (earlier i).image σ := by
    apply image_congr
    intro z hz
    have hi := (mem_filter.mp hz).2
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hi.ne (hi.trans_le hij).ne]
  unfold obs;rw [h,Equiv.Perm.mul_apply,Equiv.swap_apply_left]

theorem exchange (f : ℝ → ℝ → ℝ) (i : Fin n) :
    (orders n).mean (fun σ => ∑ j ∈ Ici i, f (obs P σ i j) (obs Q σ i j)) =
      ((n-i.val:ℕ):ℝ) * localMean P Q f i := by
  have e (j : Fin n) (hj : j ∈ Ici i) :
      (orders n).mean (fun σ => f (obs P σ i j) (obs Q σ i j)) = localMean P Q f i := by
    unfold localMean orders
    rw [←Law.uniform_equiv (Equiv.mulRight (Equiv.swap i j))
        (fun σ => f (obs P σ i i) (obs Q σ i i))]
    apply Law.congr
    intro σ _
    change f _ _ = f (obs P (σ * Equiv.swap i j) i i) (obs Q (σ * Equiv.swap i j) i i)
    rw [swap _ _ (mem_Ici.mp hj),swap _ _ (mem_Ici.mp hj)]
  calc
    _ = ∑ j ∈ Ici i, (orders n).mean (fun σ => f (obs P σ i j) (obs Q σ i j)) := by
      simp only [Law.mean,mul_sum]
      exact sum_comm
    _ = ∑ _j ∈ Ici i, localMean P Q f i := sum_congr rfl e
    _ = _ := by rw [sum_const,Fin.card_Ici,nsmul_eq_mul]

end AdderBounds.Residual
