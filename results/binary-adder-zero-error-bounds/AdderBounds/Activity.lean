module

public import AdderBounds.Forest
public import AdderBounds.Channel
import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Counting activities in the original product books
The law is the exact uniform law on all labelings of the edge set.
-/
noncomputable section
open Finset
namespace AdderBounds.Graph
variable {V E L : Type} [DecidableEq E] [Fintype E] [DecidableEq L] [Fintype L]

def mask (A : Finset L) (x : E → L) := univ.filter (fun e => x e ∈ A)
def fraction (A : Finset L) : ℝ := (A.card : ℝ) / Fintype.card L
def avg (f : (E → L) → ℝ) : ℝ := (∑ x, f x) / Fintype.card (E → L)

omit [DecidableEq L] in
lemma avg_sum {I : Type} (S : Finset I) (f : I → (E → L) → ℝ) :
    avg (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, avg (f i) := by
  unfold avg
  rw [sum_comm, sum_div]

omit [DecidableEq L] in
lemma avg_mono {f g : (E → L) → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private lemma word_count (C : E → Finset L) :
    (∑ x : E → L, if ∀ e, x e ∈ C e then (1 : ℝ) else 0) =
      ∏ e, ((C e).card : ℝ) := by
  have h := Fintype.prod_sum (κ := fun _ : E => L)
    (fun e l => if l ∈ C e then (1 : ℝ) else 0)
  simpa [Fintype.prod_boole, sum_boole, filter_mem_eq_inter] using h.symm

variable [Nonempty L]

lemma double_inclusion (F G : Finset E) (A B : Finset L) (hd : Disjoint F G) :
    avg (fun x => if F ⊆ mask A x ∧ G ⊆ mask B x then 1 else 0) =
      fraction A ^ F.card * fraction B ^ G.card := by
  let C (e : E) := if e ∈ F then A else if e ∈ G then B else univ
  have he (x : E → L) : (F ⊆ mask A x ∧ G ⊆ mask B x) ↔ ∀ e, x e ∈ C e := by
    constructor
    · rintro ⟨hF, hG⟩ e
      unfold C
      split
      · rename_i h
        exact (mem_filter.mp (hF h)).2
      · split
        · rename_i h
          exact (mem_filter.mp (hG h)).2
        · exact mem_univ _
    · intro h
      constructor
      · intro e he
        exact mem_filter.mpr ⟨mem_univ _, by simpa [C, he] using h e⟩
      · intro e he
        have hn := disjoint_left.mp hd.symm he
        exact mem_filter.mpr ⟨mem_univ _, by simpa [C, he, hn] using h e⟩
  have hL : (Fintype.card L : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hc (e : E) : ((C e).card : ℝ) =
      (Fintype.card L : ℝ) * ((if e ∈ F then fraction A else 1) *
        (if e ∈ G then fraction B else 1)) := by
    by_cases h : e ∈ F
    · have hg := disjoint_left.mp hd h
      simp [C, h, hg, fraction, mul_div_cancel₀ _ hL]
    · by_cases hg : e ∈ G <;> simp [C, h, hg, fraction, mul_div_cancel₀ _ hL]
  unfold avg
  simp_rw [he, word_count, hc]
  rw [prod_mul_distrib, prod_mul_distrib, Fintype.prod_ite_mem, Fintype.prod_ite_mem,
    prod_const, prod_const, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hL)

private lemma forest_count (d : E → Edge V) (I : Finset E) :
    (∑ F ∈ forests d univ, if F ⊆ I then (1 : ℝ) else 0) =
      (forests d I).card := by
  rw [sum_boole]
  congr 2
  ext F
  simp [forests, and_comm]


lemma single_inclusion (F : Finset E) (A : Finset L) :
    avg (fun x => if F ⊆ mask A x then 1 else 0) = fraction A ^ F.card := by
  simpa using double_inclusion F ∅ A A (disjoint_empty_right _)

private lemma joint (F G : Finset E) (A B : Finset L)
    (hd : Disjoint A B) (hp : fraction B = fraction A) :
    avg (fun x => (if F ⊆ mask A x then 1 else 0) * (if G ⊆ mask B x then 1 else 0)) =
      if Disjoint F G then fraction A ^ (F.card + G.card) else 0 := by
  have h (x : E → L) :
      (if F ⊆ mask A x then (1 : ℝ) else 0) * (if G ⊆ mask B x then 1 else 0) =
      (if F ⊆ mask A x ∧ G ⊆ mask B x then 1 else 0) := by
    by_cases hf : F ⊆ mask A x <;> simp [hf]
  simp_rw [h]
  by_cases hfg : Disjoint F G
  · rw [double_inclusion F G A B hfg, hp, pow_add]
    simp [hfg]
  · have hn (x : E → L) : ¬ (F ⊆ mask A x ∧ G ⊆ mask B x) := by
      rintro ⟨hf, hg⟩
      exact hfg (disjoint_left.mpr fun _ hf' hg' =>
        disjoint_left.mp hd (mem_filter.mp (hf hf')).2 (mem_filter.mp (hg hg')).2)
    simp [avg, hn, hfg]

variable [DecidableEq V]

theorem expected_image (d : E → Edge V) (A : Finset L) :
    (∑ F ∈ forests d univ, fraction A ^ F.card) ≤
      avg (fun x => ((imageSet d (mask A x)).card : ℝ)) := by
  calc
    _ = avg (fun x => ((forests d (mask A x)).card : ℝ)) := by
      simp_rw [← forest_count, avg_sum, single_inclusion]
    _ ≤ _ := avg_mono fun x => by exact_mod_cast image_lower d (mask A x)

theorem expected_disjoint (d d' : E → Edge V) (A B : Finset L)
    (hd : Disjoint A B) (hp : fraction B = fraction A) :
    (∑ F ∈ forests d univ, ∑ G ∈ forests d' univ with Disjoint F G,
      fraction A ^ (F.card + G.card)) ≤
      avg (fun x => ((imageSet d (mask A x)).card : ℝ) *
        (imageSet d' (mask B x)).card) := by
  calc
    _ = avg (fun x => ((forests d (mask A x)).card : ℝ) *
        (forests d' (mask B x)).card) := by
      simp_rw [← forest_count, sum_mul_sum, avg_sum, joint _ _ A B hd hp, sum_filter]
    _ ≤ _ := avg_mono fun x => mul_le_mul
      (by exact_mod_cast image_lower d (mask A x))
      (by exact_mod_cast image_lower d' (mask B x)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end AdderBounds.Graph
