module

public import GraphSpectrum.Packing.Products
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! # Greedy clique covers and maximality of fractional packing

The proof of Lemma 2.2, including the actual covered vertices, the
floor-plus-one label budget and the finite power estimate.
-/

noncomputable section
open Finset Filter
open scoped Classical
namespace GraphSpectrum
namespace Packing

/-- Put the reciprocal of a maximum clique size uniformly on the remaining
vertices. All cliques intersect the residual set in at most this many points. -/
theorem large_clique (G : Graph) (A : Finset G.V) :
    ∃ C : Finset G.V, C ⊆ A ∧ G.graph.IsClique C ∧
      (A.card : ℝ) ≤ G.kappa * C.card := by
  rcases A.eq_empty_or_nonempty with e|⟨a, ha⟩
  · subst A
    exact ⟨∅, by simp⟩
  let family := A.powerset.filter (fun C : Finset G.V => G.graph.IsClique (C : Set G.V))
  have hsingle : {a} ∈ family := by simp [family, ha]
  obtain ⟨C, hc, hmax⟩ := exists_max_image family Finset.card ⟨_, hsingle⟩
  have hpos : 0 < (C.card : ℝ) := by
    have h : 1 ≤ C.card := by simpa using hmax _ hsingle
    exact Nat.cast_pos.mpr h
  let w := fun x => if x ∈ A then (C.card : ℝ)⁻¹ else 0
  have hw : G.Feasible w := by
    refine ⟨fun x => by unfold w; split <;> positivity, ?_⟩
    intro D hD
    let E := D.filter (fun x => x ∈ A)
    have hs : E ⊆ A := fun _ h => (mem_filter.mp h).2
    have he : G.graph.IsClique E := by
      intro x hx y hy ne
      exact hD (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne
    have hsize := hmax E (mem_filter.mpr ⟨mem_powerset.mpr hs, he⟩)
    unfold w
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hpos, one_mul]
    exact Nat.cast_le.mpr hsize
  have hm : G.mass w = A.card / (C.card : ℝ) := by
    unfold Graph.mass w
    rw [← sum_filter]
    simp [div_eq_mul_inv]
  refine ⟨C, mem_powerset.mp (mem_filter.mp hc).1, (mem_filter.mp hc).2, ?_⟩
  exact (div_le_iff₀ hpos).mp (hm.symm.trans_le hw.mass_le)

/-- The labels matter only off the remaining set. -/
def PartialCover (G : Graph) (k : ℕ) (A : Finset G.V) (f : G.V → ℕ) : Prop :=
  (∀ x, x ∉ A → f x < k) ∧ ∀ x y, x ∉ A → y ∉ A → f x = f y → G.conf x y

private theorem extend_cover (G : Graph) {k : ℕ} {A C : Finset G.V} {f : G.V → ℕ}
    (hf : PartialCover G k A f) (hc : G.graph.IsClique C) :
    PartialCover G (k + 1) (A \ C) (fun x => if x ∈ C then k else f x) := by
  have prev (x) (hx : x ∉ A \ C) (hx' : x ∉ C) : x ∉ A :=
    fun h => hx (mem_sdiff.mpr ⟨h, hx'⟩)
  constructor
  · intro x hx
    dsimp only
    split
    · exact Nat.lt_succ_self _
    · rename_i h
      exact Nat.lt_succ_of_lt (hf.1 x (prev x hx h))
  · intro x y hx hy e
    by_cases ix : x ∈ C
    · by_cases iy : y ∈ C
      · by_cases he : x = y
        · exact .inl he
        · exact .inr (hc ix iy he)
      · simp only [ix, iy, ↓reduceIte] at e
        exact ((hf.1 y (prev y hy iy)).ne e.symm).elim
    · by_cases iy : y ∈ C
      · simp only [ix, iy, ↓reduceIte] at e
        exact ((hf.1 x (prev x hx ix)).ne e).elim
      · simp only [ix, iy, ↓reduceIte] at e
        exact hf.2 x y (prev x hx ix) (prev y hy iy) e

theorem greedy (G : Graph) (hG : Nonempty G.V) (k : ℕ) :
    ∃ (A : Finset G.V) (f : G.V → ℕ), PartialCover G k A f ∧
      (A.card : ℝ) ≤ (G.card : ℝ) * (1 - 1 / G.kappa)^k := by
  induction k with
  | zero => exact ⟨univ, fun _ => 0, by simp [PartialCover], by simp [Graph.card]⟩
  | succ k ih =>
    obtain ⟨A, f, hf, ha⟩ := ih
    obtain ⟨C, hC, hc, hsize⟩ := large_clique G A
    refine ⟨A \ C, fun x => if x ∈ C then k else f x, extend_cover G hf hc, ?_⟩
    have hp := packing_state.pos hG
    have hq : 0 ≤ 1 - 1 / G.kappa :=
      sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using packing_state.one_le hG))
    have hfrac : (A.card : ℝ) / G.kappa ≤ C.card :=
      (div_le_iff₀ hp).mpr (hsize.trans_eq (mul_comm _ _))
    rw [card_sdiff_of_subset hC, Nat.cast_sub (card_le_card hC), pow_succ, ← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ha hq)
    rw [mul_sub, mul_one, ← mul_div_assoc, mul_one]
    exact sub_le_sub_left hfrac _

private theorem positive_card (G : Graph) (hG : Nonempty G.V) : 1 ≤ (G.card : ℝ) := by
  have : 0 < G.card := Fintype.card_pos
  exact_mod_cast this

/-- After k steps the geometric tail has fewer than one vertex. -/
private theorem tail_lt (G : Graph) (hG : Nonempty G.V) (k : ℕ)
    (hk : G.kappa * Real.log G.card < k) :
    (G.card : ℝ) * (1 - 1 / G.kappa)^k < 1 := by
  have hc : (0 : ℝ) < G.card := zero_lt_one.trans_le (positive_card G hG)
  have hp := packing_state.pos hG
  have hq : 0 ≤ 1 - 1 / G.kappa :=
    sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using packing_state.one_le hG))
  have he : (1 - 1 / G.kappa) ≤ Real.exp (-(1 / G.kappa)) := by
    rw [sub_eq_add_neg, add_comm]
    exact Real.add_one_le_exp _
  have hlog : Real.log G.card < (k : ℝ) / G.kappa :=
    (lt_div_iff₀ hp).mpr ((mul_comm _ _).trans_lt hk)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq he k) hc.le)
  rw [← Real.exp_nat_mul, mul_neg, ← mul_div_assoc, mul_one, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_one (Real.exp_pos _)]
  exact (Real.exp_log hc).symm.trans_lt (Real.exp_lt_exp.mpr hlog)

theorem cover (G : Graph) (hG : Nonempty G.V) (k : ℕ)
    (hk : G.kappa * Real.log G.card < k) : G ≼ Graph.edgeless k := by
  obtain ⟨A, f, hf, ha⟩ := greedy G hG k
  have hsmall : (A.card : ℝ) < 1 := ha.trans_lt (tail_lt G hG k hk)
  have he : A = ∅ := card_eq_zero.mp (Nat.cast_lt_one.mp hsmall)
  have hn (x : G.V) : x ∉ A := by simp [he]
  refine ⟨fun x => ⟨f x, hf.1 x (hn x)⟩, fun x y hxy => ?_⟩
  exact hf.2 x y (hn x) (hn y) (congrArg Fin.val ((Graph.conf_edgeless _ _).mp hxy))

theorem finite_spectral {f : Graph → ℝ} (hf : IsSpectral f) (G : Graph) (hG : Nonempty G.V) :
    f G ≤ G.kappa * (1 + Real.log G.card) := by
  let k : ℕ := ⌊G.kappa * Real.log G.card⌋₊ + 1
  have hk : G.kappa * Real.log G.card < k := by
    simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (G.kappa * Real.log G.card)
  apply (hf.mono (cover G hG k hk)).trans
  rw [hf.toIsState.edgeless, mul_add, mul_one, add_comm]
  have hfloor := Nat.floor_le (mul_nonneg (packing_state.nonneg G)
    (Real.log_nonneg (positive_card G hG)))
  simpa only [k, Nat.cast_add, Nat.cast_one] using add_le_add hfloor (packing_state.one_le hG)

theorem power_bound {f : Graph → ℝ} (hf : IsSpectral f) (X : Graph)
    (hX : Nonempty X.V) (n : ℕ) :
    f X ^ n ≤ X.kappa ^ n * (1 + (n : ℝ) * Real.log X.card) := by
  have h := finite_spectral hf (X.power n) (Graph.power_nonempty hX n)
  rw [hf.power, packing_spectral.power, Graph.card_power, Nat.cast_pow, Real.log_pow] at h
  exact h

end Packing

/-- Lemma 2.2, maximality. Instead of taking nth roots, divide the finite
power bound by f(X)^n. If κ(X) < f(X), the right side tends to zero. -/
theorem spectral_le_packing {f : Graph → ℝ} (hf : IsSpectral f) (X : Graph) :
    f X ≤ X.kappa := by
  by_cases hX : Nonempty X.V
  · by_contra! h
    have hp := hf.toIsState.pos hX
    let q := X.kappa / f X
    have hq : q < 1 := (div_lt_one hp).mpr h
    have h0 : 0 ≤ q := div_nonneg (packing_state.nonneg _) hp.le
    have ht : Tendsto (fun n : ℕ => q^n * (1 + (n : ℝ) * Real.log X.card)) atTop (nhds 0) := by
      have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hq).add
        ((tendsto_pow_const_mul_const_pow_of_lt_one 1 h0 hq).mul_const (Real.log X.card))
      rw [zero_mul, zero_add] at hl
      exact hl.congr' (Eventually.of_forall fun n => by ring)
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
    apply (not_le_of_gt hn)
    unfold q
    rw [div_pow, div_mul_eq_mul_div, one_le_div (pow_pos hp n)]
    exact Packing.power_bound hf X hX n
  · have : IsEmpty X.V := not_nonempty_iff.mp hX
    apply (hf.toIsState.le_card X).trans
    simpa [Graph.card] using packing_state.nonneg X

end GraphSpectrum
