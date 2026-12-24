module
public import Patience.ButsonMinorMomentDavenportCompletion

/-! Davenport's variable-prefix bilinear reduction with the actual
finite completion envelope and no restrictions on the coefficients. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The exact maximum norm of the normalized Fourier coefficient over
all permitted integer prefix cutoffs. -/
def davenportPrefixWeight {L : ℕ} [NeZero L] (H : ℕ) (r : ZMod L) : ℝ :=
  (range (H+1)).sup' ⟨0,mem_range.mpr (Nat.succ_pos _)⟩ (fun A => ‖davenportPrefixCoeff A r‖)

private theorem davenportPrefixCoeff_norm_le {L : ℕ} [NeZero L] {H A : ℕ}
    (hA : A≤H) (r : ZMod L) :
    ‖davenportPrefixCoeff A r‖≤davenportPrefixWeight H r :=
  Finset.le_sup' (fun A => ‖davenportPrefixCoeff A r‖) (mem_range.mpr (Nat.lt_succ_of_le hA))

private theorem davenportPrefixWeight_nonneg {L : ℕ} [NeZero L] (H : ℕ) (r : ZMod L) :
    0≤davenportPrefixWeight H r :=
  (norm_nonneg (davenportPrefixCoeff 0 r)).trans (davenportPrefixCoeff_norm_le (Nat.zero_le H) r)

/-- The rational bilinear bound for actual variable integer row
prefixes, expressed using the true finite Fourier completion weight. -/
theorem davenportVariableRows_le {q L : ℕ} [NeZero q] [NeZero L] (u : (ZMod q)ˣ)
    (M H : ℕ) (hH : H≤L) (A : ℕ → ℕ) (hA : ∀ m∈range M, A m≤H) (b : ℕ → ℂ) :
    (∑ m∈range M, ‖davenportBlockWave u (A m) b m‖) ≤
      (∑ r : ZMod L, davenportPrefixWeight H r) *
        Real.sqrt ((M:ℝ)*((M/q+1:ℕ):ℝ)*q*((H/q+1:ℕ):ℝ)*(∑ h∈range H, ‖b h‖^2)) := by
  let β (r : ZMod L) (h : ℕ) := b h * ZMod.stdAddChar (r*(h:ZMod L))
  let R := Real.sqrt ((M:ℝ)*((M/q+1:ℕ):ℝ)*q*((H/q+1:ℕ):ℝ)*(∑ h∈range H, ‖b h‖^2))
  have hβ (r : ZMod L) (h : ℕ) : ‖β r h‖=‖b h‖ := by
    simp only [β,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
  have hsum (r : ZMod L) : (∑ m∈range M, ‖davenportBlockWave u H (β r) m‖)≤R := by
    change _ ≤ Real.sqrt _
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    have hh := davenportBlockWave_energy_le u M H (β r)
    simp_rw [hβ] at hh
    refine (sq_sum_le_card_mul_sum_sq (s:=range M) (f:=fun m => ‖davenportBlockWave u H (β r) m‖)).trans ?_
    rw [card_range]
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg M)]
  calc
    _ ≤ ∑ m∈range M, ∑ r : ZMod L, davenportPrefixWeight H r *
        ‖davenportBlockWave u H (β r) m‖ := by
      refine sum_le_sum (fun m hm => ?_)
      rw [davenportPrefixWave_complete u (hA m hm) hH m b]
      refine (norm_sum_le _ _).trans (sum_le_sum (fun r _ => ?_))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (davenportPrefixCoeff_norm_le (hA m hm) r) (norm_nonneg _)
    _ = ∑ r : ZMod L, davenportPrefixWeight H r *
        (∑ m∈range M, ‖davenportBlockWave u H (β r) m‖) := by
      rw [Finset.sum_comm]
      simp_rw [←Finset.mul_sum]
    _ ≤ ∑ r : ZMod L, davenportPrefixWeight H r * R := by
      exact sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hsum r) (davenportPrefixWeight_nonneg H r))
    _ = _ := by rw [Finset.sum_mul]

end
end Patience.Sharp
