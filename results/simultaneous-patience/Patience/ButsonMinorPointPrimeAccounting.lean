module
public import Patience.ButsonMinorPointPairExactCutoff
public import Patience.ButsonMinorPointAPHarmonic
public import Patience.ButsonAnalyticSaddleRange

/-! # Harper §3 completion length and exceptional primes

The shell completion has no terms when p≤2^j. Its exact floor
length bounds the near zero phase and retains the 1/p factor.
For p∣q the number of exceptional primes above the shell threshold
is bounded by the sum of their logs inside log q. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
open scoped Chebyshev
noncomputable section

/-- Literal completed interval length already used in the dyadic
bound, expressed as a reusable number. -/
def minorHarperCompletionLength (U T : ℝ) (p : ℕ) : ℕ :=
  (⌊min (2*U/(p:ℝ)) T⌋₊+1)-(⌊U/(p:ℝ)⌋₊+1)

/-- Below the shell's lower prime threshold the completed integer
interval is empty, including equality at the cut. -/
theorem minorHarperCompletionLength_eq_zero {T : ℝ} {p j : ℕ}
    (hT : 0≤T) (hp : 0<p) (hpj : (p:ℝ)≤(2:ℝ)^j) :
    minorHarperCompletionLength ((2:ℝ)^j*T) T p = 0 := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp
  have he : T≤((2:ℝ)^j*T)/(p:ℝ) := by
    apply (le_div_iff₀ hp0).2
    rw [mul_comm T]
    exact mul_le_mul_of_nonneg_right hpj hT
  unfold minorHarperCompletionLength
  exact Nat.sub_eq_zero_of_le (Nat.succ_le_succ (Nat.floor_mono ((min_le_right _ _).trans he)))

/-- Completion discards at most one unit of floor slack relative to
the interval of length U/p. -/
theorem minorHarperCompletionLength_le {U T : ℝ} {p : ℕ}
    (hU : 0≤U) (hp : 0<p) :
    (minorHarperCompletionLength U T p:ℝ) ≤ U/(p:ℝ)+1 := by
  let V := U/(p:ℝ)
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp
  have hV : 0≤V := div_nonneg hU hp0.le
  have h1 : (⌊2*V⌋₊:ℝ)≤2*V := Nat.floor_le (by positivity)
  have h2 : V < (⌊V⌋₊:ℝ)+1 := Nat.lt_floor_add_one V
  have hh : minorHarperCompletionLength U T p ≤ ⌊2*V⌋₊-⌊V⌋₊ := by
    unfold minorHarperCompletionLength
    rw [Nat.add_sub_add_right]
    apply Nat.sub_le_sub_right
    apply Nat.floor_mono
    exact (min_le_left _ _).trans_eq (by dsimp [V]; ring)
  have hle : ⌊V⌋₊≤⌊2*V⌋₊ := Nat.floor_mono (by linarith)
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_sub hle]
  linarith

/-- Harper's source prime divisor accounting, with a literal
j+1 factor and no prime distribution assumption. -/
theorem minorHarper_exceptional_prime_card_le (q j : ℕ) (hq : 0<q) :
    ((q.primeFactors.filter (fun p : ℕ => (2:ℝ)^j≤(p:ℝ))).card:ℝ) *
      (((j:ℝ)+1)*log 2/2) ≤ log (q:ℝ) := by
  classical
  let S := q.primeFactors.filter (fun p : ℕ => (2:ℝ)^j≤(p:ℝ))
  have h2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have hfac (p : ℕ) (hp : p∈q.primeFactors) : p.Prime :=
    (Nat.mem_primeFactors.mp hp).1
  have hprod : (∏ p ∈ q.primeFactors,p)≤q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  change (S.card:ℝ) * (((j:ℝ)+1)*log 2/2) ≤ log (q:ℝ)
  have hprod0 : (0:ℝ)<∏ p ∈ q.primeFactors,(p:ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (hfac p hp).pos
  calc
    _ = ∑ p ∈ S, (((j:ℝ)+1)*log 2/2) := by simp
    _ ≤ ∑ p ∈ S, log (p:ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpp,hpj⟩ := Finset.mem_filter.mp hp
      have hpp2 : (2:ℝ)≤p := by exact_mod_cast (hfac p hpp).two_le
      have h₁ := log_le_log (by norm_num : (0:ℝ)<2) hpp2
      have h₂ := log_le_log (by positivity : (0:ℝ)<2^j) hpj
      rw [log_pow] at h₂
      linarith
    _ ≤ ∑ p ∈ q.primeFactors, log (p:ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p hp _
      exact log_nonneg (by exact_mod_cast (hfac p hp).pos)
    _ = log (∏ p ∈ q.primeFactors,(p:ℝ)) := by
      symm
      apply Real.log_prod
      intro p hp
      exact_mod_cast (hfac p hp).ne_zero
    _ ≤ _ := by
      apply log_le_log hprod0
      rw [← Nat.cast_prod]
      exact_mod_cast hprod

/-- The actual logarithmically weighted reciprocal prime sum, as
used for p not dividing q, via only the checked Chebyshev upper bound. -/
theorem minorHarper_prime_log_reciprocal_le {y : ℝ} (hy : 2≤y) :
    (∑ p ∈ saddlePrimes y, log (p:ℝ)/(p:ℝ)) ≤ 8*log y := by
  classical
  let J : ℕ := ⌊log y/log 2⌋₊+1
  let f (j p : ℕ) : ℝ := if (2:ℝ)^j≤(p:ℝ) ∧ (p:ℝ)<(2:ℝ)^(j+1) then
    log (p:ℝ)/(2:ℝ)^j else 0
  have htotal : 0<log (2:ℝ) := log_pos (by norm_num)
  have hJ : (J:ℝ)≤log y/log 2+1 := by
    have h := Nat.floor_le (div_nonneg (log_nonneg (by linarith)) htotal.le :
      (0:ℝ)≤log y/log 2)
    exact_mod_cast add_le_add_left h (1:ℝ)
  calc
    _ ≤ ∑ p ∈ saddlePrimes y, ∑ j ∈ range J, f j p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hP,hpy⟩ := mem_saddlePrimes.mp hp
      have hp1 : (1:ℝ)<p := by exact_mod_cast hP.one_lt
      obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near hp1.le (by norm_num : (1:ℝ)<2)
      have hj : j<J := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).1
        (h₁.trans_lt (hpy.trans_lt (minorHarmonic_cover (by linarith))))
      calc
        _ ≤ log (p:ℝ)/(2:ℝ)^j :=
          div_le_div_of_nonneg_left (log_nonneg hp1.le) (by positivity) h₁
        _ = f j p := by simp [f,h₁,h₂]
        _ ≤ _ := Finset.single_le_sum (s:=range J) (f:=fun k => f k p)
          (fun k _ => by simp only [f]; split_ifs <;> positivity) (Finset.mem_range.mpr hj)
    _ = ∑ j ∈ range J, ∑ p ∈ saddlePrimes y, f j p := Finset.sum_comm
    _ ≤ ∑ _j ∈ range J, 2*log 4 := by
      apply Finset.sum_le_sum
      intro j _
      let P (p : ℕ) : Prop := (2:ℝ)^j≤(p:ℝ) ∧ (p:ℝ)<(2:ℝ)^(j+1)
      change (∑ p ∈ saddlePrimes y, if P p then log (p:ℝ)/(2:ℝ)^j else 0) ≤ _
      rw [← Finset.sum_filter,← Finset.sum_div]
      have hN : (∑ p ∈ (saddlePrimes y).filter P, log (p:ℝ)) ≤
          θ ((2:ℝ)^(j+1)) := by
        rw [saddle_theta_eq]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hs,_,hu⟩ := Finset.mem_filter.mp hp
          exact mem_saddlePrimes.mpr ⟨(mem_saddlePrimes.mp hs).1,hu.le⟩
        · intro p hp _
          exact log_nonneg (by exact_mod_cast (mem_saddlePrimes.mp hp).1.pos)
      calc
        _ ≤ (log 4*(2:ℝ)^(j+1))/(2:ℝ)^j :=
          div_le_div_of_nonneg_right (hN.trans (Chebyshev.theta_le_log4_mul_x (by positivity))) (by positivity)
        _ = _ := by rw [pow_succ]; field_simp
    _ = (J:ℝ)*(2*log 4) := by simp
    _ ≤ _ := by
      have he : log (4:ℝ)=2*log 2 := by
        rw [← show (2:ℝ)^2=4 by norm_num,log_pow]; norm_num
      have hlog := log_le_log (by norm_num : (0:ℝ)<2) hy
      have hh := mul_le_mul_of_nonneg_right hJ (by positivity : (0:ℝ)≤2*log 4)
      rw [he] at hh
      have he' : (log y/log 2+1)*(2*(2*log 2))=4*(log y+log 2) := by field_simp; ring
      rw [he'] at hh
      rw [he]
      linarith

/-- Harper's sum combining reciprocal primes away from q and the
actual prime divisors of q, both above the shell threshold. -/
theorem minorHarper_prime_shell_weight_le {y : ℝ} (hy : 2≤y) (q j : ℕ) (hq : 0<q) :
    (∑ p ∈ (saddlePrimes y).filter (fun p : ℕ => (2:ℝ)^j≤(p:ℝ)),
      if p∣q then (1:ℝ) else 1/(p:ℝ)) ≤
        (16*log y+2*log (q:ℝ))/(((j:ℝ)+1)*log 2) := by
  classical
  let S := (saddlePrimes y).filter (fun p : ℕ => (2:ℝ)^j≤(p:ℝ))
  let A := ((j:ℝ)+1)*log 2/2
  have hA : 0<A := by dsimp [A]; positivity
  have hlog (p : ℕ) (hp : p∈S) : A≤log (p:ℝ) := by
    obtain ⟨hpS,hpj⟩ := Finset.mem_filter.mp hp
    have hp2 : (2:ℝ)≤p := by exact_mod_cast (mem_saddlePrimes.mp hpS).1.two_le
    have h₁ := log_le_log (by norm_num : (0:ℝ)<2) hp2
    have h₂ := log_le_log (by positivity : (0:ℝ)<2^j) hpj
    rw [log_pow] at h₂
    dsimp [A]
    linarith
  have hdiv : ((S.filter (fun p : ℕ => p∣q)).card:ℝ) ≤ log (q:ℝ)/A := by
    apply (le_div_iff₀ hA).2
    refine (mul_le_mul_of_nonneg_right ?_ hA.le).trans (minorHarper_exceptional_prime_card_le q j hq)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpS,hpq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp,hpj⟩ := Finset.mem_filter.mp hpS
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨(mem_saddlePrimes.mp hpp).1,hpq,hq.ne'⟩,hpj⟩
  have hrec : (∑ p ∈ S.filter (fun p : ℕ => ¬p∣q), 1/(p:ℝ))≤8*log y/A := by
    calc
      _ ≤ ∑ p ∈ S.filter (fun p : ℕ => ¬p∣q), (log (p:ℝ)/(p:ℝ))/A := by
        apply Finset.sum_le_sum
        intro p hp
        have hpS := (Finset.mem_filter.mp hp).1
        have hp0 : (0:ℝ)<p := by exact_mod_cast (mem_saddlePrimes.mp (Finset.mem_filter.mp hpS).1).1.pos
        apply (le_div_iff₀ hA).2
        simpa only [div_mul_eq_mul_div,one_mul] using
          div_le_div_of_nonneg_right (hlog p hpS) hp0.le
      _ ≤ _ := by
        rw [← Finset.sum_div]
        apply div_le_div_of_nonneg_right _ hA.le
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) ?_).trans
          (minorHarper_prime_log_reciprocal_le hy)
        intro p hp _
        have hp1 : (1:ℝ)<p := by exact_mod_cast (mem_saddlePrimes.mp hp).1.one_lt
        positivity
  change (∑ p ∈ S, if p∣q then (1:ℝ) else 1/(p:ℝ)) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => p∣q) (fun p => if p∣q then (1:ℝ) else 1/(p:ℝ))]
  have he₁ : (∑ p ∈ S.filter (fun p : ℕ => p∣q), if p∣q then (1:ℝ) else 1/(p:ℝ)) =
      ((S.filter (fun p : ℕ => p∣q)).card:ℝ) := by
    calc
      _ = ∑ _p ∈ S.filter (fun p : ℕ => p∣q), (1:ℝ) :=
        Finset.sum_congr rfl (fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2)
      _ = _ := by simp
  have he₂ : (∑ p ∈ S.filter (fun p : ℕ => ¬p∣q), if p∣q then (1:ℝ) else 1/(p:ℝ)) =
      ∑ p ∈ S.filter (fun p : ℕ => ¬p∣q), 1/(p:ℝ) :=
    Finset.sum_congr rfl (fun p hp => ite_eq_right (Finset.mem_filter.mp hp).2)
  rw [he₁,he₂]
  refine (add_le_add hdiv hrec).trans_eq ?_
  dsimp [A]
  field_simp
  ring

end
end Patience.Sharp
