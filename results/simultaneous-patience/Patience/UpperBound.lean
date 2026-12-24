module
public import Patience.UpperSupport
public import Patience.Optimum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Common denominator for an extreme optimal row strategy -/
open Matrix Set
open scoped Matrix BigOperators
namespace Patience.Upper

/-- The common-denominator bound in Lemma 2.1. -/
@[expose] public noncomputable def heightBound (q : ℝ) (s : ℕ) : ℝ :=
  Real.sqrt s * Real.sqrt (1 + s * q^2/4) ^ s

public theorem heightBound_mono (q : ℝ) : Monotone (heightBound q) := by
  intro a b hab
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have ha : 1 ≤ Real.sqrt (1 + b*q^2/4) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b) (sq_nonneg q)]
  apply mul_le_mul (Real.sqrt_le_sqrt hab') _ (by positivity) (Real.sqrt_nonneg _)
  calc
    _ ≤ (Real.sqrt (1 + b*q^2/4)) ^ a := by
      gcongr
    _ ≤ _ := pow_le_pow_right₀ ha hab

/-- Index the actual positive support by a positive finite cardinal. -/
public theorem exists_support_enum {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : IsMixed x) :
    ∃ b, ∃ e : Fin (b+1) ↪ ι, range e = {i | 0 < x i} ∧
      (positiveSupport x).card = b+1 := by
  classical
  have hs : (positiveSupport x).Nonempty := by
    by_contra hn
    have h0 : ∀ i, x i = 0 := by
      intro i
      by_contra hh
      exact hn ⟨i,(mem_positiveSupport x i).mpr (lt_of_le_of_ne (hx.1 i) (Ne.symm hh))⟩
    simpa [h0] using hx.2
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hs).ne'
  let E := ((positiveSupport x).equivFinOfCardEq hb).symm
  let e : Fin (b+1) ↪ ι := E.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨b,e,?_,hb⟩
  ext i
  constructor
  · rintro ⟨j,rfl⟩; exact (mem_positiveSupport x _).mp (E j).property
  · intro h; have hi := (mem_positiveSupport x i).mpr h
    exact ⟨E.symm ⟨i,hi⟩, by change (E (E.symm ⟨i,hi⟩)).val = i; simp⟩

/-- For every extreme optimal distribution of an integral game, one integer
bounded by H_q(min(m,n)) clears its value and all coordinates. -/
public theorem extreme_row_denominator {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : Matrix ι κ ℤ) (q : ℝ) (hG : ∀ i j, (G i j : ℝ) ∈ Set.Icc 0 q)
    (x : ι → ℝ) (v : ℝ) (hx : IsMixed x)
    (hg : RowGuarantee (G.map (fun z : ℤ => (z : ℝ))) x v)
    (hmax : ∀ y w, IsMixed y → RowGuarantee (G.map (fun z : ℤ => (z : ℝ))) y w → w ≤ v)
    (hext : ∀ u w, IsMixed u → RowGuarantee (G.map (fun z : ℤ => (z : ℝ))) u v →
      IsMixed w → RowGuarantee (G.map (fun z : ℤ => (z : ℝ))) w v →
      (∀ i, x i = (u i + w i)/2) → u = w) :
    (positiveSupport x).card ≤ min (Fintype.card ι) (Fintype.card κ) ∧
    ∃ d : ℤ, 0 < d ∧ (d : ℝ) ≤ heightBound q (min (Fintype.card ι) (Fintype.card κ)) ∧
      (∃ a : ℤ, (d : ℝ) * v = a) ∧ ∀ i, ∃ a : ℤ, (d : ℝ) * x i = a := by
  classical
  let P := G.map (fun z : ℤ => (z : ℝ))
  obtain ⟨b,e,he,hcard⟩ := exists_support_enum x hx
  obtain ⟨f,hf,hdet⟩ := support_active_system e P x v he hx hg hmax hext
  let K : Matrix (Fin (b+1)) (Fin (b+1)) ℤ := Matrix.of fun i j => G (e j) (f i)
  have hcast : (activeMatrix K).map (fun z : ℤ => (z : ℝ)) =
      activeMatrix (Matrix.of fun i j => P (e j) (f i)) := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [K, activeMatrix, P]
  have hn : (activeMatrix K).det ≠ 0 := by
    intro h
    apply hdet
    rw [← hcast, ← Int.cast_det, h, Int.cast_zero]
  have hcard' : b+1 ≤ min (Fintype.card ι) (Fintype.card κ) := le_min
    (by simpa using Fintype.card_le_of_injective _ e.injective)
    (by simpa using Fintype.card_le_of_injective _ f.injective)
  have hxout (i : ι) (hi : i ∉ range e) : x i = 0 := by
    rw [he] at hi
    exact le_antisymm (le_of_not_gt hi) (hx.1 i)
  have hbas (a : ι → ℝ) (ha : ∀ i, i ∉ range e → a i = 0) :
      ∑ j, a (e j) = ∑ i, a i := by
    refine Fintype.sum_of_injective e e.injective (fun j => a (e j)) a ?_ ?_
    · intro i hi; exact ha i hi
    · intro j; rfl
  let X : Fin (b+1+1) → ℝ := Fin.cons v (fun i => x (e i))
  let rhs : Fin (b+1+1) → ℤ := Fin.cons 1 (fun _ => 0)
  have hsys : (activeMatrix K).map (fun z : ℤ => (z : ℝ)) *ᵥ X = fun i => (rhs i : ℝ) := by
    rw [hcast]; ext i
    cases i using Fin.cases with
    | zero =>
      simp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_succ]; simpa [X, rhs, activeMatrix] using (hbas x hxout).trans hx.2
    | succ i =>
      simp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_succ]
      simp only [X, rhs, activeMatrix, of_apply, Fin.cons_succ, Fin.cons_zero, neg_one_mul, Int.cast_zero]
      have h := (hbas (fun r => x r * P r (f i)) (fun r hr => by rw [hxout r hr, zero_mul])).trans (hf i)
      simpa only [mul_comm, neg_add_eq_zero] using h.symm
  obtain ⟨d,hd,hle,hclears⟩ := active_common_denominator K q
    (fun i j => hG (e j) (f i)) rhs X hsys hn
  refine ⟨hcard ▸ hcard', d, hd, hle.trans (heightBound_mono q hcard'), hclears 0, fun i => ?_⟩
  by_cases hi : i ∈ range e
  · obtain ⟨j,rfl⟩ := hi; exact hclears j.succ
  · exact ⟨0, by rw [hxout i hi, mul_zero, Int.cast_zero]⟩

end Patience.Upper
