module

public import Patience.Extremal
public import Mathlib.Topology.Semicontinuity.Basic

/-! # Attainment without a fixed support
Positive ranks can jump when an action leaves the support. The cost is
lower semicontinuous, not necessarily continuous, across these boundaries.
-/

open Matrix Set
namespace Patience
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A strict positive-cost superlevel is witnessed by an open condition
on the masses of sufficiently many distinct actions. -/
public theorem lt_rankCost_succ_iff {t : ℝ} (ht : 0 ≤ t) (p : ι → ℝ) (k : ℕ) :
    t < rankCost p (k+1) ↔ ∃ s : Finset ι, k+1 ≤ s.card ∧ ∀ i ∈ s, 0 < p i ∧ t * p i < 1 := by
  classical
  constructor
  · intro h
    have hk : k < (positiveSupport p).card := by
      by_contra! hnot
      rw [rankCost_eq_zero_of_lt p (k := k+1) (by omega)] at h
      exact (not_lt_of_ge ht) h
    have hl : k < (positiveCoords p).length := by simpa using hk
    have htr : t * rankProb p (k+1) < 1 := by
      apply (lt_div_iff₀ (rankProb_succ_pos p hl)).mp
      simpa only [rankCost,one_div] using h
    refine ⟨smallActions p (k+1),(card_smallActions p hk).ge,fun i hi => ⟨?_,?_⟩⟩
    · apply (mem_positiveSupport p i).mp
      rw [← union_small_large p (k+1)]
      exact Finset.mem_union_left _ hi
    · exact (mul_le_mul_of_nonneg_left (le_rankProb_of_mem_smallActions p hl hi) ht).trans_lt htr
  · rintro ⟨s,hsc,hs⟩
    have hsub : s ⊆ positiveSupport p := fun i hi => (mem_positiveSupport p i).2 (hs i hi).1
    have hk : k < (positiveSupport p).card := lt_of_lt_of_le (Nat.lt_succ_self _) (hsc.trans (Finset.card_le_card hsub))
    have hl : k < (positiveCoords p).length := by simpa using hk
    rw [rankCost,← one_div, lt_div_iff₀ (rankProb_succ_pos p hl)]
    by_contra! hbad
    have hsmall : s ⊆ smallActions p k := by
      intro i hi
      have hp := hsub hi
      rw [← union_small_large p k,Finset.mem_union] at hp
      exact hp.resolve_right fun hb => ((hs i hi).2.not_ge)
        (hbad.trans (mul_le_mul_of_nonneg_left (rankProb_le_of_mem_largeActions p hl hb) ht))
    have hnum := Finset.card_le_card hsmall
    rw [card_smallActions p hk.le] at hnum
    omega

public theorem lowerSemicontinuous_rankCost (k : ℕ) :
    LowerSemicontinuous (fun p : ι → ℝ => rankCost p k) := by
  classical
  cases k with
  | zero =>
    simpa only [rankCost,rankProb_zero, _root_.inv_zero] using
      (continuous_const (y := (0 : ℝ)) : Continuous (fun _ : ι → ℝ => (0 : ℝ))).lowerSemicontinuous
  | succ k =>
    apply lowerSemicontinuous_iff_isOpen_preimage.2
    intro t
    by_cases ht : 0 ≤ t
    · have e : (fun p : ι → ℝ => rankCost p (k+1)) ⁻¹' Ioi t =
          ⋃ s : {s : Finset ι // k+1 ≤ s.card}, ⋂ i : ↑s.val,
          {p : ι → ℝ | 0 < p i.val ∧ t * p i.val < 1} := by
        ext p
        simp only [mem_preimage,mem_Ioi,mem_iUnion,mem_iInter,mem_ofPred_eq]
        rw [lt_rankCost_succ_iff ht]
        constructor
        · rintro ⟨s,h,hs⟩
          exact ⟨⟨s,h⟩,fun i => hs _ i.prop⟩
        · rintro ⟨⟨s,h⟩,hs⟩
          exact ⟨s,h,fun i hi => hs ⟨i,hi⟩⟩
      rw [e]
      exact isOpen_iUnion fun s => isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (continuous_apply i.val)).inter
          (isOpen_lt (continuous_const.mul (continuous_apply i.val)) continuous_const)
    · have e : (fun p : ι → ℝ => rankCost p (k+1)) ⁻¹' Ioi t = univ :=
        eq_univ_iff_forall.mpr fun p => (lt_of_not_ge ht).trans_le (rankCost_nonneg p (k+1))
      rw [e]
      exact isOpen_univ

public theorem rankCost_attains_on_compact {s : Set (ι → ℝ)} (hc : IsCompact s) (hne : s.Nonempty)
    (k : ℕ) : ∃ x ∈ s, rankCost x k = sInf ((fun p => rankCost p k) '' s) := by
  obtain ⟨x,hx,hm⟩ := ((lowerSemicontinuous_rankCost (ι := ι) k).lowerSemicontinuousOn s).exists_isMinOn hne hc
  refine ⟨x,hx,le_antisymm (le_csInf (hne.image _) ?_) (csInf_le ?_ ⟨x,hx,rfl⟩)⟩
  · rintro _ ⟨z,hz,rfl⟩; exact hm hz
  · refine ⟨0,?_⟩; rintro _ ⟨z,_,rfl⟩; exact rankCost_nonneg z k

public theorem isCompact_optimalRows [Nonempty ι] [Nonempty κ] (G : Matrix ι κ ℝ) :
    IsCompact (optimalRows G) := by
  obtain ⟨x,y,v,h⟩ := exists_saddleAt G
  rw [optimalRows_eq_face h]
  simp only [← le_rowSecurity_iff]
  exact (isCompact_isMixed (ι := ι)).inter_right
    (isClosed_le (continuous_const (y := v)) (continuous_rowSecurity G))

public theorem isCompact_optimalCols [Nonempty ι] [Nonempty κ] (G : Matrix ι κ ℝ) :
    IsCompact (optimalCols G) := by
  obtain ⟨x,y,v,h⟩ := exists_saddleAt G
  rw [optimalCols_eq_face h]
  simp only [colGuarantee_iff_negTranspose,← le_rowSecurity_iff]
  exact (isCompact_isMixed (ι := κ)).inter_right (isClosed_le continuous_const (continuous_rowSecurity _))

/-- Both infima are genuine minima, attained at the same equilibrium. -/
public theorem exists_saddleAt_rankCost_inf [Nonempty ι] [Nonempty κ] (G : Matrix ι κ ℝ) (k : ℕ) :
    ∃ x y v, SaddleAt G x y v ∧ rankCost x k = rowRankInf G k ∧ rankCost y k = colRankInf G k := by
  obtain ⟨a,b,v,h⟩ := exists_saddleAt G
  obtain ⟨x,hx,ex⟩ := rankCost_attains_on_compact (isCompact_optimalRows G) ⟨a,b,v,h⟩ k
  obtain ⟨y,hy,ey⟩ := rankCost_attains_on_compact (isCompact_optimalCols G) ⟨b,a,v,h⟩ k
  rw [optimalRows_eq_face h] at hx
  rw [optimalCols_eq_face h] at hy
  exact ⟨x,y,v,⟨hx.1,hy.1,hx.2,hy.2⟩,ex,ey⟩

end
end Patience
