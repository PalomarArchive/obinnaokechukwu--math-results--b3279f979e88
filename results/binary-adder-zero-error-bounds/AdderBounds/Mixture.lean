module

public import AdderBounds.Retention
import Mathlib.Algebra.BigOperators.Field

@[expose] public section
/-! # A product law with visible or hidden active positions -/
noncomputable section
open Finset
namespace AdderBounds.Graph
variable {E L B : Type} [DecidableEq E] [Fintype E] [Fintype L] [Fintype B]

def oneMean {T : Type} [Fintype T] (f : T → ℝ) := (∑ t, f t) / Fintype.card T
def mixture (I : Finset E) (u : E → B) (e : E) : Option B :=
  if e ∈ I then some (u e) else none

def HasMixture (s : L → Option B) (β : ℝ) : Prop :=
  ∀ g : Option B → ℝ, oneMean (g ∘ s) =
    β * oneMean (g ∘ some) + (1-β) * g none

lemma mean_product (f : E → L → ℝ) :
    avg (fun y => ∏ e, f e (y e)) = ∏ e, oneMean (f e) := by
  unfold avg oneMean
  rw [prod_div_distrib, Fintype.prod_sum (κ := fun _ : E => L), prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow]

lemma avg_const [Nonempty L] (r : ℝ) : avg (fun _ : E → L => r) = r := by
  have h : (Fintype.card (E → L) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  unfold avg
  rw [sum_const, nsmul_eq_mul, card_univ, mul_div_cancel_left₀ _ h]

private lemma one_const [Nonempty B] (r : ℝ) : oneMean (fun _ : B => r) = r := by
  have h : (Fintype.card B : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  unfold oneMean
  rw [sum_const, nsmul_eq_mul, card_univ, mul_div_cancel_left₀ _ h]

private lemma fixed_product [Nonempty B] (g : E → Option B → ℝ) (I : Finset E) :
    avg (fun u => ∏ e, g e (mixture I u e)) =
      (∏ e ∈ I, oneMean (g e ∘ some)) * ∏ e ∈ univ \ I, g e none := by
  let h (e : E) (b : B) := g e (if e ∈ I then some b else none)
  rw [show avg (fun u => ∏ e, g e (mixture I u e)) = ∏ e, oneMean (h e) from mean_product h,
    ← prod_sdiff (subset_univ I), mul_comm]
  congr 1
  · refine prod_congr rfl fun e he => ?_
    simp [h, he, Function.comp_def]
  · refine prod_congr rfl fun e he => ?_
    simp [h, (mem_sdiff.mp he).2, one_const]

private lemma product_test [Nonempty B] (s : L → Option B) {β : ℝ} (hs : HasMixture s β)
    (g : E → Option B → ℝ) :
    avg (fun y => ∏ e, g e (s (y e))) =
      ∑ I, thin β I * avg (fun u => ∏ e, g e (mixture I u e)) := by
  rw [show avg (fun y => ∏ e, g e (s (y e))) = ∏ e, oneMean (g e ∘ s) from
    mean_product (fun e => g e ∘ s)]
  simp_rw [show ∀ e, oneMean (g e ∘ s) =
    β * oneMean (g e ∘ some) + (1-β) * g e none from fun e => hs (g e)]
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun I _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const,
    card_sdiff_of_subset (subset_univ I), card_univ, fixed_product]
  unfold thin
  ring

open scoped Classical

omit [Fintype L] in
private lemma point_sum (s : L → E → Option B) (f : (E → Option B) → ℝ) (y : L) :
    (∑ z, (∏ e, if s y e = z e then (1:ℝ) else 0) * f z) = f (s y) := by
  simp_rw [Fintype.prod_boole, ← funext_iff]
  simp

private lemma point_mean (s : (E → L) → E → Option B) (f : (E → Option B) → ℝ) :
    avg (fun y => f (s y)) = ∑ z,
      avg (fun y => ∏ e, if s y e = z e then 1 else 0) * f z := by
  unfold avg
  simp_rw [div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm (s := (univ : Finset (E → Option B)))]
  simp_rw [point_sum s f]

theorem mixture_test [Nonempty B] (s : L → Option B) {β : ℝ} (hs : HasMixture s β)
    (f : (E → Option B) → ℝ) :
    avg (fun y => f (s ∘ y)) = ∑ I, thin β I * avg (fun u => f (mixture I u)) := by
  rw [point_mean (fun y => s ∘ y)]
  simp_rw [point_mean (mixture _) f]
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (Finset E)))]
  refine sum_congr rfl fun z _ => ?_
  have h := product_test s hs (fun e b => if b = z e then 1 else 0)
  simp only [Function.comp_apply]
  rw [h, sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

end AdderBounds.Graph
