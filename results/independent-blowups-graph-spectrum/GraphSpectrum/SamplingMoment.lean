module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The closed-neighbourhood quadratic inequality (Section 4). All ordered
pairs, including the diagonal, contribute to the energy. -/

open Finset
open scoped Classical
noncomputable section
namespace GraphSpectrum.Sampling
variable {V : Type} [Fintype V]
def neighborhood (J : SimpleGraph V) (b : V → ℝ) (v : V) : ℝ :=
  ∑ u, if v = u ∨ J.Adj v u then b u else 0
def energy (J : SimpleGraph V) (b : V → ℝ) : ℝ :=
  ∑ v, b v * neighborhood J b v
def move (b : V → ℝ) (u v x : V) : ℝ :=
  b x + (if u = x then b v else 0) - (if v = x then b v else 0)
def carrier (b : V → ℝ) := Finset.univ.filter (fun x => b x ≠ 0)

private theorem move_linear (b f : V → ℝ) (u v : V) :
    ∑ x, move b u v x * f x =
      (∑ x, b x * f x) + b v * f u - b v * f v := by
  simp only [move, sub_mul, add_mul, ite_mul, zero_mul, sum_sub_distrib, sum_add_distrib]
  simp

private theorem move_total (b : V → ℝ) (u v : V) :
    ∑ x, move b u v x = ∑ x, b x := by
  simpa using move_linear b (fun _ => 1) u v

private theorem cross (J : SimpleGraph V) (b c : V → ℝ) :
    ∑ x, b x * neighborhood J c x = ∑ x, c x * neighborhood J b x := by
  simp only [neighborhood, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [show (v = u ∨ J.Adj v u) ↔ (u = v ∨ J.Adj u v) from
    or_congr eq_comm (J.adj_comm v u)]
  split <;> simp [mul_comm]

private theorem move_row (J : SimpleGraph V) (b : V → ℝ) (u v z : V)
    (hu : z = u ∨ J.Adj z u) (hv : z = v ∨ J.Adj z v) :
    neighborhood J (move b u v) z = neighborhood J b z := by
  simpa [neighborhood, mul_ite, hu, hv] using
    move_linear b (fun x => if z = x ∨ J.Adj z x then 1 else 0) u v

private theorem move_energy (J : SimpleGraph V) (b : V → ℝ) (u v : V)
    (h : J.Adj u v) : energy J (move b u v) =
      energy J b + 2 * b v * (neighborhood J b u - neighborhood J b v) := by
  unfold energy
  rw [move_linear, move_row J b u v u (.inl rfl) (.inr h),
      move_row J b u v v (.inr h.symm) (.inl rfl), cross J b, move_linear]
  ring

private theorem shrink_to (J : SimpleGraph V) (b : V → ℝ) (hb : ∀ x, 0 ≤ b x) (u v : V)
    (hu : b u ≠ 0) (hv : b v ≠ 0) (h : J.Adj u v)
    (hle : neighborhood J b u ≤ neighborhood J b v) :
    ∃ c : V → ℝ, (∀ x, 0 ≤ c x) ∧ carrier c ⊂ carrier b ∧
      (∑ x, c x) = ∑ x, b x ∧ energy J c ≤ energy J b := by
  have hv' : move b u v v = 0 := by simp [move, h.ne]
  refine ⟨move b u v, ?_, ?_, move_total b u v, ?_⟩
  · intro x
    by_cases hx : v = x
    · rw [← hx, hv']
    simp only [move, hx, ↓reduceIte, sub_zero]
    exact add_nonneg (hb x) (by split; exact hb v; exact le_rfl)
  · refine ⟨?_, fun hs => ?_⟩
    · intro x hx
      simp only [carrier, mem_filter, mem_univ, true_and] at hx ⊢
      by_cases hux : u = x
      · exact hux ▸ hu
      by_cases hvx : v = x
      · exact hvx ▸ hv
      simpa [move, hux, hvx] using hx
    · have hh := hs (show v ∈ carrier b from mem_filter.mpr ⟨mem_univ _, hv⟩)
      exact (mem_filter.mp hh).2 hv'
  · rw [move_energy J b u v h]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (hb v)) (sub_nonpos.mpr hle))

private theorem shrink (J : SimpleGraph V) (b : V → ℝ) (hb : ∀ x, 0 ≤ b x)
    (h : ¬J.IsIndepSet (carrier b)) :
    ∃ c : V → ℝ, (∀ x, 0 ≤ c x) ∧ carrier c ⊂ carrier b ∧
      (∑ x, c x) = ∑ x, b x ∧ energy J c ≤ energy J b := by
  rw [J.isIndepSet_iff] at h
  unfold Set.Pairwise at h
  push Not at h
  obtain ⟨u, hu, v, hv, _, huv⟩ := h
  have bu := (mem_filter.mp hu).2
  have bv := (mem_filter.mp hv).2
  rcases le_total (neighborhood J b u) (neighborhood J b v) with hle | hle
  · exact shrink_to J b hb u v bu bv huv hle
  · exact shrink_to J b hb v u bv bu huv.symm hle

private theorem independent_bound (J : SimpleGraph V) (b : V → ℝ)
    (h : J.IsIndepSet (carrier b)) :
    (∑ v, b v) ^ 2 ≤ J.indepNum * energy J b := by
  have he : energy J b = ∑ x ∈ carrier b, (b x)^2 := by
    unfold energy
    rw [← sum_subset (f := fun x => b x * neighborhood J b x)
      (subset_univ (carrier b)) (by
        intro x _ hx
        simp [carrier] at hx
        simp [hx])]
    refine sum_congr rfl fun x hx => ?_
    rw [sq, neighborhood, sum_eq_single x]
    · simp
    · intro y _ hy
      by_cases hy' : b y = 0
      · simp [hy']
      have hxy := h hx (show y ∈ carrier b from mem_filter.mpr ⟨mem_univ _, hy'⟩) hy.symm
      simp [hy.symm, hxy]
    · simp
  have hc : ((carrier b).card : ℝ) ≤ J.indepNum := by exact_mod_cast h.card_le_indepNum
  have ht : ∑ x ∈ carrier b, b x = ∑ x, b x := sum_filter_ne_zero univ
  rw [he, ← ht]
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right hc
    (sum_nonneg fun _ _ => sq_nonneg _))

/-- Lemma 4.2: quadratic bound by the independence number. -/
theorem quadratic (J : SimpleGraph V) (b : V → ℝ) (hb : ∀ x, 0 ≤ b x) :
    (∑ v, b v) ^ 2 ≤ J.indepNum * energy J b := by
  suffices ∀ s : Finset V, ∀ c : V → ℝ, (∀ x, 0 ≤ c x) → carrier c = s →
      (∑ v, c v) ^ 2 ≤ J.indepNum * energy J c from this _ b hb rfl
  intro s
  refine Finset.strongInductionOn s ?_
  intro t ih c hc htc
  subst t
  by_cases h : J.IsIndepSet (carrier c)
  · exact independent_bound J c h
  obtain ⟨d, hd, hdsub, hdtotal, hdenergy⟩ := shrink J c hc h
  rw [← hdtotal]
  exact (ih _ hdsub d hd rfl).trans (mul_le_mul_of_nonneg_left hdenergy (by positivity))
end GraphSpectrum.Sampling
