module

public import AdderBounds.Chain
import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Finite conditional laws and support-aware entropy -/

noncomputable section
open Finset Real Classical
namespace AdderBounds.Law
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (P : Law A) (F : A → B)
def given (x : A) : Law A :=
  if h : (P.push F).p (F x) = 0 then P
  else {
    p z := (if F z = F x then P.p z else 0) / (P.push F).p (F x)
    nonneg z := div_nonneg (ite_nonneg (P.nonneg _) le_rfl) ((P.push F).nonneg _)
    total := by rw [← sum_div];exact div_self h }
theorem mass_of_point {a : A} (h : P.p a ≠ 0) : (P.push F).p (F a) ≠ 0 := by
  have e : P.p a ≤ (P.push F).p (F a) := by
    simpa [push] using single_le_sum (s:=univ) (f:=fun z => if F z = F a then P.p z else 0)
      (fun _ _ => ite_nonneg (P.nonneg _) le_rfl) (mem_univ a)
  exact (lt_of_lt_of_le (lt_of_le_of_ne (P.nonneg a) h.symm) e).ne'

theorem given_support {x z : A} (hx : P.p x ≠ 0) (hz : (P.given F x).p z ≠ 0) :
    F z = F x ∧ P.p z ≠ 0 := by
  rw [given, dite_eq_right (P.mass_of_point F hx)] at hz
  exact ⟨by by_contra hn; simp [hn] at hz, by intro h; simp [h] at hz⟩

theorem given_push (G : A → C) {x : A} (hx : P.p x ≠ 0) (c : C) :
    ((P.given F x).push G).p c = (P.push (fun z => (F z,G z))).p (F x,c) /
      (P.push F).p (F x) := by
  rw [given,dite_eq_right (P.mass_of_point F hx)]
  unfold push
  dsimp only
  rw [sum_div]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : G z = c <;> simp [h]

theorem tower (g : A → ℝ) :
    P.mean (fun x => (P.given F x).mean g) = P.mean g := by
  calc
    _ = ∑ x, ∑ z, if F x = F z then P.p x / (P.push F).p (F z) * (P.p z * g z)
                       else 0 := by
      unfold mean
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : P.p x = 0
      · simp [hx]
      simp only [given, dite_eq_right (P.mass_of_point F hx),mul_sum]
      refine sum_congr rfl fun z _ => ?_
      by_cases h : F x = F z
      · simp only [h, ite_eq_left, mul_div_assoc, div_mul_eq_mul_div]
      · simp [h,Ne.symm h]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : P.p z = 0
      · simp [hz]
      have e : ∑ x, (if F x=F z then P.p x else 0) = (P.push F).p (F z) := rfl
      have eq (x : A) : (if F x = F z then P.p x / (P.push F).p (F z) * (P.p z * g z) else 0) =
          (if F x=F z then P.p x else 0) / (P.push F).p (F z)*(P.p z * g z) := by split <;> simp
      simp only [eq, ←sum_mul, ←sum_div, e,
        div_self (P.mass_of_point F hz), one_mul]

theorem chain_given (G : A → C) :
    P.mean (fun x => ((P.given F x).push G).entropy) =
      (P.push (fun z => (F z,G z))).entropy - (P.push F).entropy := by
  let H z := (F z,G z)
  let g (z : A) := -logb 2 ((P.push H).p (H z)) - -logb 2 ((P.push F).p (F z))
  calc
    _ = P.mean (fun x => (P.given F x).mean g) := by
      apply P.congr
      intro x hx
      rw [entropy,push_mean]
      apply congr
      intro z hz
      obtain ⟨he,hz'⟩ := P.given_support F hx hz
      rw [P.given_push F G hx,← he]
      change -logb 2 ((P.push H).p (H z) / (P.push F).p (F z)) = g z
      rw [logb_div (P.mass_of_point H hz') (P.mass_of_point F hz')]
      unfold g
      ring
    _ = _ := by simp only [tower,g,H,sub,entropy,push_mean]

theorem push_comp (G : B → C) : (P.push F).push G = P.push (fun a => G (F a)) := by
  apply ext
  intro c
  simpa [mean,push] using P.push_mean F (fun b => if G b = c then 1 else 0)

@[simp] theorem push_id : P.push id = P := by
  ext a; simp [push]

theorem remaining :
    P.mean (fun x => (P.given F x).entropy) = P.entropy - (P.push F).entropy := by
  have e : Function.Injective (fun z => (F z,id z)) := fun _ _ h => (Prod.mk.inj h).2
  simpa only [push_id,P.inj_entropy e] using P.chain_given F id

theorem support_entropy (hi : Set.InjOn F {x | P.p x ≠ 0}) :
    (P.push F).entropy = P.entropy := by
  rw [entropy,push_mean,entropy]
  apply P.congr
  intro a ha
  unfold push
  dsimp
  rw [sum_eq_single a]
  · simp
  · intro b _ hb
    by_cases h : P.p b = 0
    · simp [h]
    · simp [show F b ≠ F a from fun ht => hb (hi h ha ht)]
  · simp

theorem cross_support (Q : Law A) (h : ∀ a, P.p a ≠ 0 → Q.p a ≠ 0) :
    P.entropy ≤ P.mean (fun a => -logb 2 (Q.p a)) := by
  apply sub_nonpos.mp
  rw [entropy,← sub]
  refine le_trans (b:=∑ a, (Q.p a-P.p a)/log 2) (sum_le_sum fun a _ => ?_) ?_
  · dsimp
    by_cases ha : P.p a = 0
    · rw [ha,zero_mul,sub_zero]
      exact div_nonneg (Q.nonneg _) (log_pos (by norm_num)).le
    have hp := lt_of_le_of_ne (P.nonneg a) (Ne.symm ha)
    have hq := lt_of_le_of_ne (Q.nonneg a) (h a ha).symm
    rw [sub_neg_eq_add,neg_add_eq_sub,logb,logb,←sub_div,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (log_pos (by norm_num)).le
    have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hp)) hp.le
    rwa [log_div hq.ne' hp.ne',mul_sub (P.p a) (Q.p a/P.p a),
      mul_div_cancel₀ _ ha,mul_one] at hl
  · simp only [←sum_div,sum_sub_distrib,Q.total,P.total,sub_self,zero_div,le_refl]

theorem subadditive {n : ℕ} (D : Law (Word n A)) :
    D.entropy ≤ ∑ i, (D.push (fun x => x i)).entropy := by
  let p (i : Fin n) := D.push (fun x => x i)
  let Q : Law (Word n A) := {
    p := fun x => ∏ i, (p i).p (x i)
    nonneg := fun x => prod_nonneg (fun i _ => (p i).nonneg _)
    total := by
      rw [←Fintype.prod_sum (κ:=fun _ : Fin n => A) (fun i => (p i).p)]
      simp only [Law.total,prod_const_one] }
  have h (x : Word n A) (hx : D.p x ≠ 0) : Q.p x ≠ 0 :=
    prod_ne_zero_iff (s:=univ) |>.mpr (fun i _ => D.mass_of_point (fun y => y i) hx)
  refine le_trans (D.cross_support Q h) (le_of_eq ?_)
  calc
    _ = D.mean (fun x => ∑ i, -logb 2 ((p i).p (x i))) := by
      apply D.congr
      intro x hx
      change -logb 2 (∏ i, (p i).p (x i)) = _
      rw [logb_prod _ _ (prod_ne_zero_iff.mp (h x hx)),sum_neg_distrib]
    _ = _ := by simp only [mean_sum,entropy,push_mean,p]
end AdderBounds.Law
