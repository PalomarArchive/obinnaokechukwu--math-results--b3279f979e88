module
public import Patience.ButsonMinorMomentDivisorTuples
public import Mathlib.Analysis.PSeries

/-! Bourgain's truncated-divisor moment at nonzero frequencies
(as used in the large-values argument and recited in Henriot–Hughes
Proposition 4.8). -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The nonzero-frequency truncated-divisor moment on a positive
interval has no power loss other than the prescribed exponent on Q. -/
theorem momentDivisors_power_bound {B : ℕ} (hB : 0<B) {η : ℝ} (hη : 0<η) :
    ∃ K : ℝ, 0<K ∧ ∀ Q X : ℕ, 0<Q →
      (∑ n∈Icc 1 X, ((momentDivisors Q n).card:ℝ)^B) ≤ K*(X:ℝ)*(Q:ℝ)^η := by
  let t : ℝ := η/(2*B)
  let ε : ℝ := t/B
  have hBc : (0:ℝ)<B := by exact_mod_cast hB
  have ht : 0<t := div_pos hη (by positivity)
  have hε : 0<ε := div_pos ht hBc
  obtain ⟨C,hC,hdiv⟩ := natural_divisor_count_rpow_bound hε
  let f (l : ℕ) : ℝ := (l:ℝ)^(-1-t)
  have hf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hfn (l : ℕ) : 0≤f l := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let T := ∑' l, f l
  have hT : 0<T := by
    have h1 := hf.le_tsum 1 (fun i _ => hfn i)
    simp [f] at h1
    linarith
  refine ⟨C^B*T,by positivity,?_⟩
  intro Q X hQ
  let M := Q^B
  have hMc : (0:ℝ)<M := by exact_mod_cast (pow_pos hQ B)
  have hQc : (0:ℝ)<Q := by exact_mod_cast hQ
  have hBε : ε*B=t := div_mul_cancel₀ _ hBc.ne'
  have hBη : (B:ℝ)*(2*t)=η := by
    dsimp [t]
    field_simp
  have hMp : (M:ℝ)^(2*t)=(Q:ℝ)^η := by
    change ((Q^B:ℕ):ℝ)^(2*t)=(Q:ℝ)^η
    push_cast
    rw [← Real.rpow_natCast,←Real.rpow_mul hQc.le,hBη]
  have hnat : (∑ n∈Icc 1 X, ((momentDivisors Q n).card:ℝ)^B) ≤
      ∑ l∈Icc 1 M, (l.divisors.card:ℝ)^B * ((X/l:ℕ):ℝ) := by
    exact_mod_cast momentDivisors_power_sum_le B Q X
  have hterm (l : ℕ) (hl : l∈Icc 1 M) :
      (l.divisors.card:ℝ)^B*((X/l:ℕ):ℝ) ≤ (C^B*X*(Q:ℝ)^η)*f l := by
    have hl0 : 0<l := (mem_Icc.mp hl).1
    have hlc : (0:ℝ)<l := by exact_mod_cast hl0
    have hlM : (l:ℝ)≤M := by exact_mod_cast (mem_Icc.mp hl).2
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv l hl0) B
    rw [mul_pow, ← Real.rpow_natCast ((l:ℝ)^ε), ← Real.rpow_mul hlc.le,hBε] at hpow
    have hquot : ((X/l:ℕ):ℝ) ≤ X/(l:ℝ) := by
      apply (le_div_iff₀ hlc).2
      exact_mod_cast Nat.div_mul_le_self X l
    have hs : (l:ℝ)^(2*t) ≤ (M:ℝ)^(2*t) := Real.rpow_le_rpow hlc.le hlM (by positivity)
    calc
      _ ≤ (C^B*(l:ℝ)^t)*(X/(l:ℝ)) :=
        mul_le_mul hpow hquot (Nat.cast_nonneg _) (by positivity)
      _ = (C^B*X*(l:ℝ)^(2*t))*f l := by
        dsimp only [f]
        rw [mul_assoc (C^B*(X:ℝ)), ← Real.rpow_add hlc]
        rw [show 2*t+(-1-t)=t-1 by ring, Real.rpow_sub_one hlc.ne']
        ring
      _ ≤ _ := by
        rw [←hMp]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (hfn _)
  calc
    _ ≤ ∑ l∈Icc 1 M, (l.divisors.card:ℝ)^B*((X/l:ℕ):ℝ) := hnat
    _ ≤ ∑ l∈Icc 1 M, (C^B*X*(Q:ℝ)^η)*f l := sum_le_sum hterm
    _ = (C^B*X*(Q:ℝ)^η) * (∑ l ∈ Icc 1 M, f l) := by rw [Finset.mul_sum]
    _ ≤ (C^B*X*(Q:ℝ)^η)*T := mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun l _ => hfn l)) (by positivity)
    _ = _ := by ring

end
end Patience.Sharp
