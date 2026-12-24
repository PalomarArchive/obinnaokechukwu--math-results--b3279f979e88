module
public import Patience.ButsonMajorTruncatedAssembly
public import Mathlib.Analysis.PSeries

/-! # Uniform denominator summations for the source major-arc errors -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem smoothMajorReducedCenters_sum_real (Q : ℝ) (hQ : 0≤Q)
    (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ smoothMajorReducedCenters Q, F i.1 i.2) =
      ∑ q ∈ range (⌊Q⌋₊+1), ∑ a ∈ (range q).filter (fun a => a.Coprime q), F q a := by
  have h := congrArg Complex.reAddGroupHom
    (smoothMajorReducedCenters_sum Q hQ (fun q a => (F q a:ℂ)))
  simpa only [map_sum,Complex.reAddGroupHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,Complex.ofReal_re] using h

/-- Major-wave errors can be summed uniformly over all rational centers:
there are at most q available numerators and t is separated from 2. -/
theorem smoothMajor_denominator_rpow_sum {t₀ : ℝ} (ht₀ : 2<t₀) :
    ∃ C : ℝ, 0<C ∧ ∀ (Q t : ℝ), 0≤Q → t₀≤t →
      (∑ i ∈ smoothMajorReducedCenters Q, (i.1:ℝ)^(-t)) ≤ C := by
  let F (q : ℕ) := (q:ℝ)^(1-t₀)
  have hF : Summable F := Real.summable_nat_rpow.mpr (by linarith)
  have hF₀ (q : ℕ) : 0≤F q := rpow_nonneg (by positivity) _
  have hsum : 0 ≤ ∑' q, F q := tsum_nonneg hF₀
  refine ⟨(∑' q, F q)+1,by linarith,?_⟩
  intro Q t hQ ht
  rw [smoothMajorReducedCenters_sum_real Q hQ (fun q _ => (q:ℝ)^(-t))]
  calc
    _ ≤ ∑ q ∈ range (⌊Q⌋₊+1), F q := by
      apply Finset.sum_le_sum
      intro q _
      by_cases hq : q=0
      · subst q
        simp [hF₀ 0]
      · have hq₀ : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero hq
        have hq₁ : (1:ℝ)≤q := by exact_mod_cast Nat.pos_of_ne_zero hq
        rw [Finset.sum_const,nsmul_eq_mul]
        calc
          _ ≤ (q:ℝ)*(q:ℝ)^(-t) := by
            apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hq₀.le _)
            exact_mod_cast (Finset.card_filter_le (s := range q) (fun a => a.Coprime q)).trans_eq (card_range q)
          _ ≤ (q:ℝ)*(q:ℝ)^(-t₀) := mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_exponent_le hq₁ (neg_le_neg ht)) hq₀.le
          _ = F q := by
            change _ = (q:ℝ)^(1-t₀)
            rw [rpow_sub hq₀,rpow_one,rpow_neg hq₀.le,div_eq_mul_inv]
    _ ≤ (∑' q, F q)+1 := (hF.sum_le_tsum _ (fun q _ => hF₀ q)).trans (by simp)

/-- Counting the numerators preserves the sharp power (Q^{2-3α+3ε})
in the tail of the archimedean cutoff. -/
theorem smoothMajor_arch_denominator_rpow_sum {Q ε : ℝ} (hQ : 1≤Q) (he : 0≤ε) :
    (∑ i ∈ smoothMajorReducedCenters Q, (i.1:ℝ)^(-1+3*ε)) ≤ Q^(1+3*ε) := by
  have hQ₀ : 0≤Q := zero_le_one.trans hQ
  rw [smoothMajorReducedCenters_sum_real Q hQ₀ (fun q _ => (q:ℝ)^(-1+3*ε))]
  have hQnat : (⌊Q⌋₊:ℝ)≤Q := Nat.floor_le hQ₀
  calc
    _ ≤ ∑ q ∈ (range (⌊Q⌋₊+1)).erase 0, Q^(3*ε) := by
      rw [← Finset.sum_erase_add _ _ (by simp : 0 ∈ range (⌊Q⌋₊+1))]
      simp only [range_zero,filter_empty,sum_empty,add_zero]
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hq₀,hqR⟩ := Finset.mem_erase.mp hq
      have hq' : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero hq₀
      have hqQ : (q:ℝ)≤Q := ((Nat.le_floor_iff hQ₀).mp
        (Nat.le_of_lt_succ (Finset.mem_range.mp hqR)))
      rw [Finset.sum_const,nsmul_eq_mul]
      calc
        _ ≤ (q:ℝ)*(q:ℝ)^(-1+3*ε) := by
          apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hq'.le _)
          exact_mod_cast (Finset.card_filter_le (s := range q) (fun a => a.Coprime q)).trans_eq (card_range q)
        _ = (q:ℝ)^(3*ε) := by
          calc
            _ = (q:ℝ)^(1:ℝ)*(q:ℝ)^(-1+3*ε) := by rw [rpow_one]
            _ = (q:ℝ)^((1:ℝ)+(-1+3*ε)) := (rpow_add hq' _ _).symm
            _ = _ := by ring_nf
        _ ≤ Q^(3*ε) := rpow_le_rpow hq'.le hqQ (by positivity)
    _ = (⌊Q⌋₊:ℝ)*Q^(3*ε) := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (by simp),card_range]
      congr 2
    _ ≤ Q^(1+3*ε) := by
      rw [rpow_add (zero_lt_one.trans_le hQ),rpow_one]
      exact mul_le_mul_of_nonneg_right hQnat (rpow_nonneg hQ₀ _)

end
end Patience.Sharp
