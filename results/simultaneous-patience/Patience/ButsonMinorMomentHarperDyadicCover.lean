module
public import Patience.ButsonMinorMomentDiscrepancyRows
public import Patience.ButsonMinorPointAPHarmonic

/-! Exact open-left, closed-right dyadic row covering for the
weighted Harper §4 pair bound, with inactive rows removed. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- A positive-weighted finite friable interval is covered by the
actual dyadic rows, starting at a natural anchor and stopping once
the lower row endpoint exceeds the true cap. -/
theorem harperDyadicRow_cover_le {S : Finset ℕ} {T X : ℕ} (hT : 0<T)
    {y Y B : ℝ} (hY : 1≤Y)
    (hS : ∀ m∈S, m∈friables X y ∧ T<m ∧ (m:ℝ)≤T*Y ∧ (m:ℝ)≤B)
    (f : ℕ→ℝ) (hf : ∀ m, 0≤f m) :
    (∑ m∈S,f m)≤∑ j∈(range (⌊log Y/log 2⌋₊+1)).filter
      (fun j : ℕ => ((2^j*T:ℕ):ℝ)≤B),
      ∑ m∈momentFriableRow (2^j*T) y, f m := by
  classical
  let J := ⌊log Y/log 2⌋₊+1
  let I := (range J).filter (fun j : ℕ => ((2^j*T:ℕ):ℝ)≤B)
  let U (j : ℕ) := momentFriableRow (2^j*T) y
  let g (m j : ℕ) : ℝ := if m∈U j then f m else 0
  have hg (m j : ℕ) : 0≤g m j := by
    dsimp [g]
    split_ifs <;> first | exact hf _ | exact le_rfl
  have hTR : (0:ℝ)<T := by exact_mod_cast hT
  have hcover (m : ℕ) (hm : m∈S) : ∃ j∈I,m∈U j := by
    obtain ⟨hmX,hmT,hmY,hmB⟩ := hS m hm
    obtain ⟨_,hm0,hmP⟩ := mem_friables_iff.mp hmX
    have hTm : (T:ℝ)≤(m-1:ℕ) := by exact_mod_cast (show T≤m-1 by omega)
    have hlow : 1≤((m-1:ℕ):ℝ)/(T:ℝ) :=
      (le_div_iff₀ hTR).2 (by simpa using hTm)
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hlow (by norm_num : (1:ℝ)<2)
    have hyU : ((m-1:ℕ):ℝ)/(T:ℝ)<(2:ℝ)^J := by
      apply (div_lt_iff₀ hTR).2
      have hmm : ((m-1:ℕ):ℝ)≤m := by exact_mod_cast Nat.sub_le m 1
      exact (hmm.trans hmY).trans_lt (by
        simpa only [mul_comm] using mul_lt_mul_of_pos_right (minorHarmonic_cover hY) hTR)
    have hjJ : j<J := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).1 (hj.trans_lt hyU)
    have hlowN : 2^j*T≤m-1 := by exact_mod_cast (le_div_iff₀ hTR).1 hj
    have hhighN : m-1<2^(j+1)*T := by exact_mod_cast (div_lt_iff₀ hTR).1 hj'
    have hlow' : 2^j*T<m := by omega
    have hup : m≤2*(2^j*T) := by
      have he : (2^j*2)*T=2*(2^j*T) := by ring
      rw [pow_succ,he] at hhighN
      omega
    have hjI : j∈I := mem_filter.mpr ⟨mem_range.mpr hjJ,
      (by exact_mod_cast hlow'.le : ((2^j*T:ℕ):ℝ)≤m).trans hmB⟩
    refine ⟨j,hjI,mem_filter.mpr ⟨?_,hlow'⟩⟩
    exact mem_friables_iff.mpr ⟨hup,hm0,hmP⟩
  calc
    _ ≤ ∑ m∈S,∑ j∈I,g m j := by
      apply sum_le_sum
      intro m hm
      obtain ⟨j,hj,hmu⟩ := hcover m hm
      rw [show f m=g m j by simp [g,hmu]]
      exact single_le_sum (fun k _ => hg m k) hj
    _ = ∑ j∈I,∑ m∈S,g m j := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      dsimp only [g]
      rw [←sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun m hm => (mem_filter.mp hm).2) (fun m _ _ => hf m)

end
end Patience.Sharp
