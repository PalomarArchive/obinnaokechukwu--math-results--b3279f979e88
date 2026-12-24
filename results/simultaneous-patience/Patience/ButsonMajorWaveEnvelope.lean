module
public import Patience.ButsonMajorDenominatorTail
public import Patience.ButsonAnalyticDecay
public import Patience.ButsonAnalyticCircle

/-! # The actual archimedean-arithmetic major model envelope

Drappeau–Shao, Lemmas 4.1–4.2 and Appendix A.4, at k=1.
The published bound on the model is unconditional. The approximation
of the actual friable wave by this model is a separate analytic result. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

theorem smoothModulusWave_primitive_norm_le (q : ℕ) [nz : NeZero q]
    {α : ℝ} (ha : 0<α) (ha1 : α≤1) (y : ℝ) (a : ZMod q) (hunit : IsUnit a) :
    ‖smoothModulusWave q α y a‖ ≤ (2:ℝ)^q.primeFactors.card*(q:ℝ)^(-α) := by
  revert a hunit nz
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p m hp hm =>
    intro nz a hunit
    have hp0 : (0:ℝ)≤p := by positivity
    have hunit' : a.val.Coprime (p^m) := by
      rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
      exact hunit
    have hn : ¬p∣a.val :=
      hp.coprime_iff_not_dvd.mp ((Nat.coprime_pow_right_iff hm a.val p).mp hunit').symm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [smoothModulusWave_prime_pow hp,Nat.primeFactors_prime_pow (by omega) hp,
      card_singleton,pow_one,Nat.cast_pow,← rpow_natCast (p:ℝ),← rpow_mul hp0,mul_comm (j.succ:ℝ) (-α)]
    exact localSmoothWave_primitive_norm_le hp j ha ha1 y a hn
  | zero =>
    intro nz a hu
    exact (NeZero.ne 0 rfl).elim
  | one =>
    intro nz a hu
    classical
    have hz (b : ZMod 1) : b=0 := Subsingleton.elim _ _
    simp [smoothModulusWave,smoothModulusWeight_one,hz]
  | coprime q r hq hr hc IHq IHr =>
    intro nz a hunit
    let _ : NeZero q := ⟨by omega⟩
    let _ : NeZero r := ⟨by omega⟩
    obtain ⟨⟨b,c⟩,rfl⟩ := (smoothFrequencyCRT hc).surjective a
    obtain ⟨hb,hc'⟩ := (smoothFrequencyCRT_isUnit hc b c).mp hunit
    rw [smoothModulusWave_mul hc,norm_mul,Nat.primeFactors_mul (by omega) (by omega),
      Finset.card_union_of_disjoint hc.disjoint_primeFactors,pow_add,Nat.cast_mul,
      Real.mul_rpow (by positivity : (0:ℝ)≤q) (by positivity : (0:ℝ)≤r)]
    calc
      _ ≤ ((2:ℝ)^q.primeFactors.card*(q:ℝ)^(-α)) *
          ((2:ℝ)^r.primeFactors.card*(r:ℝ)^(-α)) :=
        mul_le_mul (IHq b hb) (IHr c hc') (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Uniform arbitrary q^ε loss for the actual primitive arithmetic wave. -/
theorem smoothModulusWave_primitive_norm_le_rpow {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (α y : ℝ), 0<α → α≤1 →
      ∀ a : ZMod q, IsUnit a → ‖smoothModulusWave q α y a‖ ≤ C*(q:ℝ)^(-α+ε) := by
  obtain ⟨C,hC,h⟩ := eight_pow_primeFactors_le he
  refine ⟨C,hC,?_⟩
  intro q _ α y ha ha1 a hu
  have hq0 : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  calc
    _ ≤ (2:ℝ)^q.primeFactors.card*(q:ℝ)^(-α) :=
      smoothModulusWave_primitive_norm_le q ha ha1 y a hu
    _ ≤ (8:ℝ)^q.primeFactors.card*(q:ℝ)^(-α) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (rpow_nonneg hq0.le _)
    _ ≤ (C*(q:ℝ)^ε)*(q:ℝ)^(-α) := mul_le_mul_of_nonneg_right
      (h q (NeZero.ne q)) (rpow_nonneg hq0.le _)
    _ = _ := by rw [mul_assoc,← rpow_add hq0,add_comm ε]

/-- Source model H_{a/q} Φ̌(l,α) in terms of the same actual factors. -/
def smoothMajorModel (q : ℕ) [NeZero q] (α y l : ℝ) (a : ZMod q) : ℂ :=
  smoothArchWave α l * smoothModulusWave q α y a

/-- The source Lemmas 4.1–4.2 product envelope on the actual model. -/
theorem smoothMajorModel_norm_le {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (α y l : ℝ), 0<α → α≤1 →
      ∀ a : ZMod q, IsUnit a →
        ‖smoothMajorModel q α y l a‖ ≤ C*((q:ℝ)*(1+|l|))^(-α+ε) := by
  obtain ⟨C,hC,h⟩ := smoothModulusWave_primitive_norm_le_rpow he
  refine ⟨10*C,by positivity,?_⟩
  intro q _ α y l ha ha1 a hu
  have hq0 : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hp : (1:ℝ)≤1+|l| := by linarith [abs_nonneg l]
  have hd := rpow_le_rpow_of_exponent_le hp (show -α≤ -α+ε by linarith)
  rw [smoothMajorModel,norm_mul]
  calc
    _ ≤ (10*(1+|l|)^(-α)) * (C*(q:ℝ)^(-α+ε)) :=
      mul_le_mul (smoothArchWave_decay ha ha1 l) (h q α y ha ha1 a hu) (norm_nonneg _) (by positivity)
    _ ≤ (10*(1+|l|)^(-α+ε)) * (C*(q:ℝ)^(-α+ε)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity)
    _ = _ := by rw [Real.mul_rpow hq0.le (by positivity)]; ring

end
end Patience.Sharp
