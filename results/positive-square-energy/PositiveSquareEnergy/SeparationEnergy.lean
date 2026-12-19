module

public import PositiveSquareEnergy.Spectral
public import PositiveSquareEnergy.SeparationPolynomials

@[expose] public section

/-!
# Negative square energies for J* and the one-leaf example

The characteristic polynomial root multisets in `eq:separate` retain
all the quadratic multiplicities. The reflected cubic contributes one
negative root and the reflected quintic contributes two.
-/

namespace PositiveSquareEnergy

open Polynomial SimpleGraph Real Set

/-- Sum the squared negative real parts over roots with algebraic multiplicity. -/
noncomputable def negativeRootSquareSum (p : ℂ[X]) : ℝ :=
  (p.roots.map fun z => if z.re < 0 then z.re ^ 2 else 0).sum

theorem negativeRootSquareSum_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    negativeRootSquareSum (G.adjMatrix ℂ).charpoly = graphNegativeEnergy G := by
  rw [negativeRootSquareSum, (G.isHermitian_adjMatrix ℂ).roots_charpoly_eq_eigenvalues]
  rw [Multiset.map_map, graphNegativeEnergy, negativeEnergy, Finset.sum_eq_multiset_sum]
  rfl

theorem negativeRootSquareSum_mul {p q : ℂ[X]} (h : p * q ≠ 0) :
    negativeRootSquareSum (p * q) = negativeRootSquareSum p + negativeRootSquareSum q := by
  rw [negativeRootSquareSum, roots_mul h, Multiset.map_add, Multiset.sum_add]
  rfl

theorem negativeRootSquareSum_pow (p : ℂ[X]) (n : ℕ) :
    negativeRootSquareSum (p ^ n) = n * negativeRootSquareSum p := by
  unfold negativeRootSquareSum
  rw [roots_pow]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, Multiset.map_add, Multiset.sum_add, ih, Nat.cast_succ, add_mul, one_mul]

theorem separation_quadratic_five :
    (X ^ 2 + X - 1 : ℂ[X]).roots =
      (([↑((-1 - √5) / 2 : ℝ), ↑((-1 + √5) / 2 : ℝ)] : List ℂ) : Multiset ℂ) ∧
    (-1 - √5) / 2 < 0 ∧ 0 < (-1 + √5) / 2 ∧
    ((-1 - √5) / 2) ^ 2 = (3 + √5) / 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn : (-1 - √5) / 2 < 0 := by nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  have hp : 0 < (-1 + √5) / 2 := by nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  refine ⟨?_, hn, hp, ?_⟩
  · apply roots_eq_of_card_sandwich
    · intro h
      have he := congrArg (Polynomial.eval (0 : ℂ)) h
      norm_num at he
    · simp only [Multiset.coe_card, List.length_cons, List.length_nil]
      compute_degree
    · simp only [Multiset.coe_nodup, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        Complex.ofReal_inj, not_or, List.nodup_nil, not_false_eq_true]
      repeat' first | constructor | linarith
    · intro z hz
      simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · have h : ((-1 - √5) / 2) ^ 2 + ((-1 - √5) / 2) - 1 = 0 := by nlinarith
        have hz := congrArg Complex.ofReal h
        push_cast at hz
        rw [Polynomial.IsRoot.def]
        simpa using hz
      · have h : ((-1 + √5) / 2) ^ 2 + ((-1 + √5) / 2) - 1 = 0 := by nlinarith
        have hz := congrArg Complex.ofReal h
        push_cast at hz
        rw [Polynomial.IsRoot.def]
        simpa using hz
  · nlinarith

theorem separation_quadratic_thirteen :
    (X ^ 2 - X - 3 : ℂ[X]).roots =
      (([↑((1 - √13) / 2 : ℝ), ↑((1 + √13) / 2 : ℝ)] : List ℂ) : Multiset ℂ) ∧
    (1 - √13) / 2 < 0 ∧ 0 < (1 + √13) / 2 ∧
    ((1 - √13) / 2) ^ 2 = (7 - √13) / 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  have hn : (1 - √13) / 2 < 0 := by nlinarith [Real.sqrt_nonneg (13 : ℝ)]
  have hp : 0 < (1 + √13) / 2 := by nlinarith [Real.sqrt_nonneg (13 : ℝ)]
  refine ⟨?_, hn, hp, ?_⟩
  · apply roots_eq_of_card_sandwich
    · intro h
      have he := congrArg (Polynomial.eval (0 : ℂ)) h
      norm_num at he
    · simp only [Multiset.coe_card, List.length_cons, List.length_nil]
      compute_degree
    · simp only [Multiset.coe_nodup, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        Complex.ofReal_inj, not_or, List.nodup_nil, not_false_eq_true]
      repeat' first | constructor | linarith
    · intro z hz
      simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · have h : ((1 - √13) / 2) ^ 2 - ((1 - √13) / 2) - 3 = 0 := by nlinarith
        have hz := congrArg Complex.ofReal h
        push_cast at hz
        rw [Polynomial.IsRoot.def]
        simpa using hz
      · have h : ((1 + √13) / 2) ^ 2 - ((1 + √13) / 2) - 3 = 0 := by nlinarith
        have hz := congrArg Complex.ofReal h
        push_cast at hz
        rw [Polynomial.IsRoot.def]
        simpa using hz
  · nlinarith

private theorem negativeRootSquareSum_neg (p : ℂ[X]) :
    negativeRootSquareSum (-p) = negativeRootSquareSum p := by
  rw [negativeRootSquareSum, roots_neg]
  rfl

private theorem negativeRootSquareSum_linear {x : ℝ} (h : 0 ≤ x) :
    negativeRootSquareSum (X - C (x : ℂ)) = 0 := by
  simp [negativeRootSquareSum, roots_X_sub_C, not_lt.mpr h]

private theorem negativeRootSquareSum_five :
    negativeRootSquareSum (X ^ 2 + X - 1) = (3 + √5) / 2 := by
  obtain ⟨hr, hn, hp, hs⟩ := separation_quadratic_five
  rw [negativeRootSquareSum, hr]
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, Complex.ofReal_re,
    ite_eq_left hn, ite_eq_right (not_lt.mpr hp.le), hs]
  simp

private theorem negativeRootSquareSum_thirteen :
    negativeRootSquareSum (X ^ 2 - X - 3) = (7 - √13) / 2 := by
  obtain ⟨hr, hn, hp, hs⟩ := separation_quadratic_thirteen
  rw [negativeRootSquareSum, hr]
  simp only [Multiset.map_coe, List.map_cons, List.map_nil, Complex.ofReal_re,
    ite_eq_left hn, ite_eq_right (not_lt.mpr hp.le), hs]
  simp

theorem graphNegativeEnergy_jStar :
    ∃ c ∈ Ioo (2 : ℝ) (2115 / 1000), separationCubic c = 0 ∧
      graphNegativeEnergy jStar = (3 + √5) + (7 - √13) / 2 + c ^ 2 := by
  obtain ⟨a, b, c, ha, hb, hc, _, _, hr, hrts⟩ := separationCubic_roots
  refine ⟨c, hc, hr, ?_⟩
  have hn := (jStar.adjMatrix ℂ).charpoly_monic.ne_zero
  rw [charpoly_jStar_factored, neg_ne_zero] at hn
  have hq := (mul_ne_zero_iff.mp hn).1
  have ht := (mul_ne_zero_iff.mp hq).1
  rw [← negativeRootSquareSum_charpoly, charpoly_jStar_factored,
    negativeRootSquareSum_neg, negativeRootSquareSum_mul hn, negativeRootSquareSum_mul hq,
    negativeRootSquareSum_mul ht, negativeRootSquareSum_pow]
  have hl : negativeRootSquareSum (X - 1) = 0 := by
    simpa using negativeRootSquareSum_linear (show (0 : ℝ) ≤ 1 by norm_num)
  have hx : negativeRootSquareSum (separationCubic (-X)) = c ^ 2 := by
    have hna : ¬ 0 < a := by linarith [ha.2]
    have hnb : ¬ 0 < b := not_lt.mpr hb.2.le
    have hpc : 0 < c := by linarith [hc.1]
    rw [negativeRootSquareSum, hrts]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, Complex.neg_re,
      Complex.ofReal_re, neg_lt_zero, ite_eq_right hna, ite_eq_right hnb, ite_eq_left hpc, neg_sq]
    simp
  rw [hl, hx, negativeRootSquareSum_five, negativeRootSquareSum_thirteen]
  push_cast
  ring

theorem graphNegativeEnergy_pentagonLeaves_one :
    ∃ d e : ℝ, d ∈ Ioo (842 / 1000) 1 ∧ e ∈ Ioo (2202 / 1000) 3 ∧
      separationQuintic d = 0 ∧ separationQuintic e = 0 ∧
      graphNegativeEnergy (pentagonLeaves 1) = 3 * (3 + √5) / 2 + d ^ 2 + e ^ 2 := by
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, _, _, _, hrd, hre, hrts⟩ :=
    separationQuintic_roots
  refine ⟨d, e, hd, he, hrd, hre, ?_⟩
  have hn := ((pentagonLeaves 1).adjMatrix ℂ).charpoly_monic.ne_zero
  rw [charpoly_pentagonLeaves_one_factored, neg_ne_zero] at hn
  have hq := (mul_ne_zero_iff.mp hn).1
  rw [← negativeRootSquareSum_charpoly, charpoly_pentagonLeaves_one_factored,
    negativeRootSquareSum_neg, negativeRootSquareSum_mul hn, negativeRootSquareSum_mul hq,
    negativeRootSquareSum_pow]
  have hl : negativeRootSquareSum (X - 2) = 0 := by
    simpa [map_ofNat] using negativeRootSquareSum_linear (show (0 : ℝ) ≤ 2 by norm_num)
  have hx : negativeRootSquareSum (separationQuintic (-X)) = d ^ 2 + e ^ 2 := by
    have hna : ¬ 0 < a := by linarith [ha.2]
    have hnb : ¬ 0 < b := by linarith [hb.2]
    have hnc : ¬ 0 < c := not_lt.mpr hc.2.le
    have hpd : 0 < d := by linarith [hd.1]
    have hpe : 0 < e := by linarith [he.1]
    rw [negativeRootSquareSum, hrts]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, Complex.neg_re,
      Complex.ofReal_re, neg_lt_zero, ite_eq_right hna, ite_eq_right hnb, ite_eq_right hnc, ite_eq_left hpd,
      ite_eq_left hpe, neg_sq]
    simp
  rw [hl, hx, negativeRootSquareSum_five]
  push_cast
  ring

end PositiveSquareEnergy
