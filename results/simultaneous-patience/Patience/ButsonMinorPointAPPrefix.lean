module
public import Patience.ButsonMinorPointPairAssembly

/-! # Harper §3 dyadic progression split at the true right cutoff

For the off-zero term the published proof partitions the range of
each right member using [0,qy] followed by [2^j qy, 2^(j+1) qy].
This module proves the exact count cover and elementary initial term.
The same true ambient cutoff also applies to close right pairs. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- Right factors retain the actual cutoff X/U in the published
bilinear shell (with q in the phase independent of the shell). -/
theorem minorShellRight_subset_true_cutoff (X : ℕ) (y U : ℝ) (p : ℕ) :
    minorShellRight X y U p ⊆ friables ⌊(X:ℝ)/U⌋₊ y := by
  classical
  intro m hm
  obtain ⟨hmf,hmU,_⟩ := Finset.mem_filter.mp hm
  obtain ⟨_,hm0,hmp⟩ := mem_friables_iff.mp hmf
  exact mem_friables_iff.mpr ⟨Nat.le_floor hmU,hm0,hmp⟩

/-- The source's initial progression through qy costs at most y+1
integer slots. No density information is used. -/
theorem minorAPPrefix_initial_bound (X a q : ℕ) {y : ℝ}
    (hq : 0<q) (hy : 0≤y) :
    ((minorSmoothProgression X y 0 ((q:ℝ)*y) a q).card:ℝ)≤y+1 := by
  let S := minorSmoothProgression X y 0 ((q:ℝ)*y) a q
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have h := minorProgression_card_le_real S hq (B:=0) (Z:=(q:ℝ)*y) (by positivity)
    (fun n hn => ⟨(Finset.mem_filter.mp hn).2.1,(Finset.mem_filter.mp hn).2.2.1⟩)
    (fun n hn => (Finset.mem_filter.mp hn).2.2.2)
  rwa [mul_comm, mul_div_cancel_right₀ _ hq0.ne'] at h

/-- The prefix residue count is at most its actual initial segment
and the sum of actual progression counts on the source dyadic
intervals. Boundary overlap only makes the upper bound larger. -/
theorem minorAPPrefix_card_le_dyadic (X a q J : ℕ) {y : ℝ}
    (hq : 0<q) (hy : 0<y) (hJ : (X:ℝ)<(2:ℝ)^J*((q:ℝ)*y)) :
    ((minorSmoothProgression X y 0 X a q).card:ℝ) ≤
      y+1 + ∑ j ∈ range J,
        (minorSmoothProgression X y ((2:ℝ)^j*((q:ℝ)*y))
          ((2:ℝ)^j*((q:ℝ)*y)) a q).card := by
  classical
  let T := (q:ℝ)*y
  let P := minorSmoothProgression X y 0 X a q
  let D (j : ℕ) := minorSmoothProgression X y ((2:ℝ)^j*T) ((2:ℝ)^j*T) a q
  let A := minorSmoothProgression X y 0 T a q
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hT : 0<T := mul_pos hq0 hy
  have hsubset : P ⊆ A ∪ (range J).biUnion D := by
    intro n hn
    obtain ⟨hns,hlo,hhi,hr⟩ := Finset.mem_filter.mp hn
    by_cases hnt : (n:ℝ)≤T
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hns,hlo,by simpa using hnt,hr⟩)
    · have h1 : 1≤(n:ℝ)/T := by
        apply (le_div_iff₀ hT).2
        simpa using (not_le.mp hnt).le
      obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near h1 (by norm_num : (1:ℝ)<2)
      have hj : j<J := by
        apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).1
        refine h₁.trans_lt ((div_lt_iff₀ hT).2 ?_)
        exact (le_trans hhi (by simp)).trans_lt hJ
      have hn₁ := (le_div_iff₀ hT).1 h₁
      have hn₂ := (div_lt_iff₀ hT).1 h₂
      have he : (2:ℝ)^(j+1)*T = (2:ℝ)^j*T+(2:ℝ)^j*T := by rw [pow_succ]; ring
      rw [he] at hn₂
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_range.mpr hj,Finset.mem_filter.mpr ⟨hns,hn₁,hn₂.le,hr⟩⟩)
  change (P.card:ℝ) ≤ _
  rw [Nat.cast_sum]
  have hnat : P.card≤A.card + ∑ j ∈ range J, (D j).card :=
    (Finset.card_le_card hsubset).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le) _))
  have hr : (P.card:ℝ) ≤ (A.card:ℝ) + ∑ j ∈ range J, ((D j).card:ℝ) := by exact_mod_cast hnat
  exact hr.trans (add_le_add_left (minorAPPrefix_initial_bound X a q hq hy.le) _)

end
end Patience.Sharp
