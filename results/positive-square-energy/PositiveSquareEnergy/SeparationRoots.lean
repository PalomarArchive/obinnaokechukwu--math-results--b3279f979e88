module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

/-!
# Isolating every root in the two-pentagon comparison

For `eq:separate` we locate all real roots of h₃ and h₅, including the
negative ones. The strict intervals give distinct roots up to the full
degree, so reflection gives the complete multiset with multiplicities.
-/

namespace PositiveSquareEnergy

open Polynomial Set

/-- The cubic h₃ in the factorization for J*. -/
def separationCubic {R : Type*} [CommRing R] (x : R) : R := x ^ 3 - 4 * x - 1

/-- The quintic h₅ in the factorization for G₁. -/
def separationQuintic {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 5 + x ^ 4 - 6 * x ^ 3 - 5 * x ^ 2 + 5 * x + 2

theorem separationCubic_signs :
    separationCubic (2 : ℝ) < 0 ∧ 0 < separationCubic (2115 / 1000 : ℝ) := by
  norm_num [separationCubic]

theorem separationQuintic_signs :
    0 < separationQuintic (842 / 1000 : ℝ) ∧ separationQuintic (1 : ℝ) < 0 ∧
      separationQuintic (2202 / 1000 : ℝ) < 0 ∧ 0 < separationQuintic (3 : ℝ) := by
  norm_num [separationQuintic]

/-- Distinct roots up to the degree already give the full root multiset. -/
theorem roots_eq_of_card_sandwich {p : ℂ[X]} {s : Multiset ℂ} (hp : p ≠ 0)
    (hd : p.natDegree ≤ s.card) (hn : s.Nodup) (hr : ∀ z ∈ s, p.IsRoot z) :
    p.roots = s := by
  have hs : s ≤ p.roots := (Multiset.le_iff_subset hn).mpr fun z hz =>
    (Polynomial.mem_roots hp).mpr (hr z hz)
  exact (Multiset.eq_of_le_of_card_le hs ((Polynomial.card_roots' p).trans hd)).symm

/-- Strict isolation and full multiplicity count for h₃(−X). -/
theorem separationCubic_roots :
    ∃ a b c : ℝ, a ∈ Ioo (-2) (-1) ∧ b ∈ Ioo (-1) 0 ∧ c ∈ Ioo 2 (2115 / 1000) ∧
      separationCubic a = 0 ∧ separationCubic b = 0 ∧ separationCubic c = 0 ∧
      (separationCubic (-X : ℂ[X])).roots =
        (([-(a : ℂ), -(b : ℂ), -(c : ℂ)] : List ℂ) : Multiset ℂ) := by
  have hf : Continuous (separationCubic : ℝ → ℝ) := by
    unfold separationCubic
    fun_prop
  obtain ⟨a, ha, hra⟩ := intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -1) hf.continuousOn
    (show 0 ∈ Ioo _ _ from by norm_num [separationCubic, Set.mem_Ioo])
  obtain ⟨b, hb, hrb⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 0) hf.continuousOn
    (show 0 ∈ Ioo _ _ from by norm_num [separationCubic, Set.mem_Ioo])
  obtain ⟨c, hc, hrc⟩ := intermediate_value_Ioo (by norm_num : (2 : ℝ) ≤ 2115 / 1000)
    hf.continuousOn (show 0 ∈ Ioo _ _ from separationCubic_signs)
  refine ⟨a, b, c, ha, hb, hc, hra, hrb, hrc, ?_⟩
  apply roots_eq_of_card_sandwich
  · intro h
    have he := congrArg (Polynomial.eval (0 : ℂ)) h
    norm_num [separationCubic] at he
  · simp only [Multiset.coe_card, List.length_cons, List.length_nil]
    unfold separationCubic
    compute_degree
  · simp only [Set.mem_Ioo] at ha hb hc
    simp only [Multiset.coe_nodup, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      neg_inj, Complex.ofReal_inj, not_or, List.nodup_nil, not_false_eq_true]
    repeat' first | constructor | linarith
  · have reflect (x : ℝ) (hx : separationCubic x = 0) :
        (separationCubic (-X : ℂ[X])).IsRoot (-(x : ℂ)) := by
      rw [Polynomial.IsRoot.def]
      unfold separationCubic at hx ⊢
      simp
      have hz := congrArg Complex.ofReal hx
      push_cast at hz
      exact hz
    intro z hz
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact reflect a hra
    · exact reflect b hrb
    · exact reflect c hrc

/-- Strict isolation and full multiplicity count for h₅(−X). -/
theorem separationQuintic_roots :
    ∃ a b c d e : ℝ, a ∈ Ioo (-3) (-2) ∧ b ∈ Ioo (-2) (-1) ∧ c ∈ Ioo (-1) 0 ∧
      d ∈ Ioo (842 / 1000) 1 ∧ e ∈ Ioo (2202 / 1000) 3 ∧
      separationQuintic a = 0 ∧ separationQuintic b = 0 ∧ separationQuintic c = 0 ∧
      separationQuintic d = 0 ∧ separationQuintic e = 0 ∧
      (separationQuintic (-X : ℂ[X])).roots =
        (([-(a : ℂ), -(b : ℂ), -(c : ℂ), -(d : ℂ), -(e : ℂ)] : List ℂ) : Multiset ℂ) := by
  have hf : Continuous (separationQuintic : ℝ → ℝ) := by
    unfold separationQuintic
    fun_prop
  obtain ⟨a, ha, hra⟩ := intermediate_value_Ioo (by norm_num : (-3 : ℝ) ≤ -2) hf.continuousOn
    (show 0 ∈ Ioo _ _ from by norm_num [separationQuintic, Set.mem_Ioo])
  obtain ⟨b, hb, hrb⟩ := intermediate_value_Ioo' (by norm_num : (-2 : ℝ) ≤ -1) hf.continuousOn
    (show 0 ∈ Ioo _ _ from by norm_num [separationQuintic, Set.mem_Ioo])
  obtain ⟨c, hc, hrc⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 0) hf.continuousOn
    (show 0 ∈ Ioo _ _ from by norm_num [separationQuintic, Set.mem_Ioo])
  obtain ⟨hl, hu, hl', hu'⟩ := separationQuintic_signs
  obtain ⟨d, hd, hrd⟩ := intermediate_value_Ioo' (by norm_num : (842 / 1000 : ℝ) ≤ 1)
    hf.continuousOn (show 0 ∈ Ioo _ _ from ⟨hu, hl⟩)
  obtain ⟨e, he, hre⟩ := intermediate_value_Ioo (by norm_num : (2202 / 1000 : ℝ) ≤ 3)
    hf.continuousOn (show 0 ∈ Ioo _ _ from ⟨hl', hu'⟩)
  refine ⟨a, b, c, d, e, ha, hb, hc, hd, he, hra, hrb, hrc, hrd, hre, ?_⟩
  apply roots_eq_of_card_sandwich
  · intro h
    have he := congrArg (Polynomial.eval (0 : ℂ)) h
    norm_num [separationQuintic] at he
  · simp only [Multiset.coe_card, List.length_cons, List.length_nil]
    unfold separationQuintic
    compute_degree
  · simp only [Set.mem_Ioo] at ha hb hc hd he
    simp only [Multiset.coe_nodup, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      neg_inj, Complex.ofReal_inj, not_or, List.nodup_nil, not_false_eq_true]
    repeat' first | constructor | linarith
  · have reflect (x : ℝ) (hx : separationQuintic x = 0) :
        (separationQuintic (-X : ℂ[X])).IsRoot (-(x : ℂ)) := by
      rw [Polynomial.IsRoot.def]
      unfold separationQuintic at hx ⊢
      simp
      have hz := congrArg Complex.ofReal hx
      push_cast at hz
      exact hz
    intro z hz
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact reflect a hra
    · exact reflect b hrb
    · exact reflect c hrc
    · exact reflect d hrd
    · exact reflect e hre

end PositiveSquareEnergy
