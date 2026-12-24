module
public import Patience.ButsonMajorHarperNormalLog
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.PSeries

/-! # The bounded higher-prime-power correction in Harper §3.1

At real part at least 3/4 the prime power correction in the
logarithmic derivative is absolutely bounded, uniformly in the
character and the cutoff. This does not estimate the first prime terms. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Set
open ArithmeticFunction hiding log
noncomputable section

/-- The actual prime part of the finite twisted logarithmic derivative,
before restoring the minus sign and the prime powers. -/
def smoothCharacterPrimeLogMoment (y : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (s : ℂ) : ℂ :=
  ∑ p ∈ saddlePrimes y, (log (p:ℝ):ℂ)*χ (p:ZMod m)*smoothPerronGeo p s

/-- A summable envelope for the omitted powers at fixed real part ≥3/4. -/
theorem smoothCharacterLogSlope_prime_error :
    ∃ C : ℝ, 0≤C ∧ ∀ (y : ℝ) (m : ℕ) (χ : DirichletCharacter ℂ m) (s : ℂ),
      3/4≤s.re →
      ‖smoothCharacterLogSlope y χ s + smoothCharacterPrimeLogMoment y χ s‖≤C := by
  let d := 1-(2:ℝ)^(-(3/4):ℝ)
  have hd : 0<d := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let f (p : ℕ) : ℝ := (4/d)*(p:ℝ)^(-(5/4):ℝ)
  have hf : Summable f := by
    exact (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
  have hf₀ (p : ℕ) : 0≤f p := by unfold f; positivity
  refine ⟨∑' p, f p, tsum_nonneg hf₀, ?_⟩
  intro y m χ s hs
  unfold smoothCharacterLogSlope smoothCharacterPrimeLogMoment
  rw [← sum_add_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (hf.sum_le_tsum _ (fun _ _ => hf₀ _)))
  intro p hp
  have hp' := (mem_saddlePrimes.mp hp).1
  have hp₂ : (2:ℝ)≤p := by exact_mod_cast hp'.two_le
  have hp₁ : (1:ℝ)<p := by linarith
  let r := χ (p:ZMod m)*smoothPerronGeo p s
  let A := (log (p:ℝ):ℂ)
  have hr₀ : ‖r‖≤(p:ℝ)^(-(3/4):ℝ) := by
    change ‖χ (p:ZMod m)*smoothPerronGeo p s‖≤_
    rw [norm_mul,smoothPerronGeo_norm hp']
    refine (mul_le_of_le_one_left (rpow_nonneg (by positivity : 0≤(p:ℝ)) _) (χ.norm_le_one _)).trans ?_
    exact rpow_le_rpow_of_exponent_le hp₁.le (by linarith)
  have hr₁ : ‖r‖≤(2:ℝ)^(-(3/4):ℝ) :=
    hr₀.trans (rpow_le_rpow_of_nonpos (by norm_num) hp₂ (by norm_num))
  have hden : d≤‖1-r‖ := by
    calc
      _ ≤ 1-‖r‖ := sub_le_sub_left hr₁ 1
      _ ≤ _ := by simpa only [norm_one] using norm_sub_norm_le (1:ℂ) r
  have hne : 1-r≠0 := by exact norm_pos_iff.mp (hd.trans_le hden)
  have he : -A*r/(1-r)+A*r = -A*r^2/(1-r) := by
    field_simp
    ring
  have hA : ‖A‖=log (p:ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hp₁.le)]
  have hlog : log (p:ℝ)≤4*(p:ℝ)^((1/4):ℝ) := by
    have h := Real.log_le_rpow_div (show 0≤(p:ℝ) by positivity) (show (0:ℝ)<1/4 by norm_num)
    nlinarith only [h]
  have hsq : ‖r‖^2≤(p:ℝ)^(-(3/2):ℝ) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hr₀ 2
    rw [← Real.rpow_mul_natCast (show 0≤(p:ℝ) by positivity)] at h
    norm_num at h ⊢
    exact h
  change ‖-A*r/(1-r)+A*χ (p:ZMod m)*smoothPerronGeo p s‖≤f p
  rw [mul_assoc A, ← show r=χ (p:ZMod m)*smoothPerronGeo p s from rfl, he,
    norm_div,norm_mul,norm_neg,norm_pow,hA]
  calc
    _ ≤ (4*(p:ℝ)^((1/4):ℝ)*(p:ℝ)^(-(3/2):ℝ))/d := by
      apply div_le_div₀ (by positivity) _ hd hden
      exact mul_le_mul hlog hsq (sq_nonneg _) (by positivity)
    _ = f p := by
      unfold f
      rw [mul_assoc 4,← Real.rpow_add (show 0<(p:ℝ) by positivity)]
      norm_num
      ring

/-- The actual finite von Mangoldt sum in Harper's Lemma 1. -/
def smoothCharacterMangoldtMoment (y : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, (vonMangoldt n:ℂ)*χ (n:ZMod m)*smoothPerronGeo n s

private theorem normal_mangoldt_pow {m p k : ℕ}
    (χ : DirichletCharacter ℂ m) (s : ℂ) (hp : p.Prime) (hk : k≠0) :
    (vonMangoldt (p^k):ℂ)*χ ((p^k:ℕ):ZMod m)*smoothPerronGeo (p^k) s =
      (log (p:ℝ):ℂ)*(χ (p:ZMod m)*smoothPerronGeo p s)^k := by
  rw [vonMangoldt_apply_pow hk,vonMangoldt_apply_prime hp,Nat.cast_pow,map_pow,mul_pow]
  unfold smoothPerronGeo
  rw [Nat.cast_pow,Real.log_pow,Complex.ofReal_mul,Complex.ofReal_natCast,← Complex.exp_natCast_mul]
  have he : -s*((k:ℂ)*(log (p:ℝ):ℂ))=(k:ℂ)*(-s*(log (p:ℝ):ℂ)) := by ring
  rw [he,mul_assoc]

private theorem normal_mangoldt_expand {m : ℕ} (χ : DirichletCharacter ℂ m)
    (s : ℂ) {y : ℝ} (hy : 2≤y) :
    smoothCharacterMangoldtMoment y χ s =
      smoothCharacterPrimeLogMoment y χ s +
      ∑ k ∈ Finset.Ioc 1 ⌊log y/log 2⌋₊,
        ∑ p ∈ saddlePrimes (y^((1:ℝ)/k)),
          (log (p:ℝ):ℂ)*(χ (p:ZMod m)*smoothPerronGeo p s)^k := by
  let F (n : ℕ) := (vonMangoldt n:ℂ)*χ (n:ZMod m)*smoothPerronGeo n s
  have hF (n : ℕ) : (if IsPrimePow n then F n else 0) = F n := by
    split_ifs with h
    · rfl
    · have hz : vonMangoldt n=0 := vonMangoldt_eq_zero_iff.mpr h
      simp [F,hz]
  unfold smoothCharacterMangoldtMoment
  change (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, F n)=_
  rw [← sum_filter_of_ne (p:=IsPrimePow)]
  · rw [Chebyshev.sum_PrimePow_eq_sum_sum F (by linarith)]
    have H : 1≤⌊log y/log 2⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_one,le_div_iff₀ (log_pos (by norm_num)),one_mul]
      exact log_le_log (by norm_num) hy
    have hp (u : ℝ) : (Finset.Ioc 0 ⌊u⌋₊).filter Nat.Prime = saddlePrimes u := by
      ext p
      simp only [mem_filter,Finset.mem_Ioc,mem_saddlePrimes]
      exact ⟨fun h => ⟨h.2,(Nat.le_floor_iff' h.2.ne_zero).mp h.1.2⟩,
        fun h => ⟨⟨h.1.pos,(Nat.le_floor_iff' h.1.ne_zero).mpr h.2⟩,h.1⟩⟩
    simp_rw [hp]
    rw [← Finset.add_sum_Ioc_eq_sum_Icc H]
    congr 1
    · simp only [Nat.cast_one,div_one,rpow_one,pow_one]
      unfold smoothCharacterPrimeLogMoment
      apply sum_congr rfl
      intro p h
      simp [F,vonMangoldt_apply_prime (mem_saddlePrimes.mp h).1]
    · apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro p hp
      exact normal_mangoldt_pow χ s (mem_saddlePrimes.mp hp).1
        (by have := (Finset.mem_Ioc.mp hk).1; omega)
  · intro n _ hn
    by_contra h
    exact hn ((hF n).symm.trans (ite_eq_right h))

private theorem normal_prime_power_envelope (p : ℕ) (hp : p.Prime)
    {R : ℝ} (hR : 0≤R) (hRp : R≤(p:ℝ)^(-(3/4):ℝ)) (S : Finset ℕ)
    (hS : ∀ k∈S, 2≤k) :
    ∑ k ∈ S, log (p:ℝ)*R^k ≤
      (4/(1-(2:ℝ)^(-(3/4):ℝ)))*(p:ℝ)^(-(5/4):ℝ) := by
  let r := (p:ℝ)^(-(3/4):ℝ)
  let d := 1-(2:ℝ)^(-(3/4):ℝ)
  have hp₀ : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hp₂ : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hp₁ : (1:ℝ)<p := by linarith
  have hr₀ : 0≤r := by positivity
  have hd : 0<d := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hrd : d≤1-r :=
    sub_le_sub_left (rpow_le_rpow_of_nonpos (by norm_num) hp₂ (by norm_num)) 1
  have hr₁ : r<1 := by linarith
  have hL := log_nonneg hp₁.le
  have h₀ : ∑ k ∈ S, log (p:ℝ)*R^k ≤ ∑ k ∈ S, log (p:ℝ)*r^k :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hRp _) hL
  have h₁ : ∑ k ∈ S, log (p:ℝ)*r^k =
      ∑ k ∈ S.image (fun k => k-2), (log (p:ℝ)*r^2)*r^k := by
    rw [Finset.sum_image]
    · apply sum_congr rfl
      intro k hk
      rw [mul_assoc,← pow_add,show 2+(k-2)=k by have := hS k hk; omega]
    · intro a ha b hb hab
      have := hS a ha
      have := hS b hb
      change a-2=b-2 at hab
      omega
  have hg := summable_geometric_of_lt_one hr₀ hr₁
  have h₂ := (hg.mul_left (log (p:ℝ)*r^2)).sum_le_tsum (S.image (fun k => k-2))
    (fun k _ => by positivity)
  rw [hg.tsum_mul_left,tsum_geometric_of_lt_one hr₀ hr₁] at h₂
  have hrsq : r^2=(p:ℝ)^(-(3/2):ℝ) := by
    unfold r
    rw [← rpow_mul_natCast hp₀.le]
    norm_num
  have hlog : log (p:ℝ)≤4*(p:ℝ)^((1/4):ℝ) := by
    have h := log_le_rpow_div hp₀.le (show (0:ℝ)<1/4 by norm_num)
    nlinarith only [h]
  refine h₀.trans (h₁.le.trans (h₂.trans ?_))
  rw [← div_eq_mul_inv,hrsq]
  calc
    _ ≤ (4*(p:ℝ)^((1/4):ℝ)*(p:ℝ)^(-(3/2):ℝ))/d := by
      apply div_le_div₀ (by positivity) _ hd hrd
      exact mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = _ := by
      rw [mul_assoc 4,← rpow_add hp₀]
      norm_num
      ring

/-- The actual von Mangoldt sum differs from its prime part by a
uniform, absolutely bounded contribution of the higher prime powers. -/
theorem smoothCharacterMangoldtMoment_prime_error :
    ∃ C : ℝ, 0≤C ∧ ∀ (y : ℝ) (m : ℕ) (χ : DirichletCharacter ℂ m) (s : ℂ),
      2≤y → 3/4≤s.re →
      ‖smoothCharacterMangoldtMoment y χ s - smoothCharacterPrimeLogMoment y χ s‖≤C := by
  let f (p : ℕ) : ℝ := (4/(1-(2:ℝ)^(-(3/4):ℝ)))*(p:ℝ)^(-(5/4):ℝ)
  have hd : 0<1-(2:ℝ)^(-(3/4):ℝ) :=
    sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hf : Summable f := (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
  have hf₀ (p : ℕ) : 0≤f p := by unfold f; positivity
  refine ⟨∑' p, f p,tsum_nonneg hf₀,?_⟩
  intro y m χ s hy hs
  rw [normal_mangoldt_expand χ s hy,add_sub_cancel_left]
  let K := Finset.Ioc 1 ⌊log y/log 2⌋₊
  let A (p : ℕ) := χ (p:ZMod m)*smoothPerronGeo p s
  have hsub (k : ℕ) (hk : k∈K) : saddlePrimes (y^((1:ℝ)/k)) ⊆ saddlePrimes y := by
    intro p hp
    obtain ⟨hp,hpu⟩ := mem_saddlePrimes.mp hp
    refine mem_saddlePrimes.mpr ⟨hp,hpu.trans ?_⟩
    have hk' : (1:ℝ)≤k := by exact_mod_cast ((Finset.mem_Ioc.mp hk).1.le)
    exact rpow_le_self_of_one_le (by linarith) (one_div_le_one_div_of_le zero_lt_one hk' |>.trans_eq (by norm_num))
  have hnorm (p : ℕ) (hp : p.Prime) (k : ℕ) :
      ‖(log (p:ℝ):ℂ)*A p^k‖ = log (p:ℝ)*‖A p‖^k := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (log_nonneg (by exact_mod_cast hp.one_le))]
  change ‖∑ k ∈ K, ∑ p ∈ saddlePrimes (y^((1:ℝ)/k)),
    (log (p:ℝ):ℂ)*A p^k‖≤∑' p, f p
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun k =>
    ∑ p ∈ saddlePrimes y, log (p:ℝ)*‖A p‖^k) (fun k hk => ?_)).trans ?_)
  · refine (norm_sum_le _ _).trans ((sum_congr rfl (fun p hp =>
      hnorm p (mem_saddlePrimes.mp hp).1 k)).le.trans ?_)
    exact sum_le_sum_of_subset_of_nonneg (hsub k hk) (fun p hp _ =>
      mul_nonneg (log_nonneg (by exact_mod_cast (mem_saddlePrimes.mp hp).1.one_le)) (by positivity))
  · rw [sum_comm]
    refine (sum_le_sum (fun p hp => ?_)).trans (hf.sum_le_tsum _ (fun _ _ => hf₀ _))
    have hprime := (mem_saddlePrimes.mp hp).1
    have ha : ‖A p‖≤(p:ℝ)^(-(3/4):ℝ) := by
      unfold A
      rw [norm_mul,smoothPerronGeo_norm hprime]
      refine (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans ?_
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hprime.one_le) (by linarith)
    exact normal_prime_power_envelope p hprime (norm_nonneg _) ha K
      (fun k hk => by have := (Finset.mem_Ioc.mp hk).1; omega)

/-- Uniform additive correction connecting the literal log derivative to
the finite von Mangoldt moment used in the published Lemma 1. -/
theorem smoothCharacterLogSlope_le_mangoldt :
    ∃ C : ℝ, 0≤C ∧ ∀ (y : ℝ) (m : ℕ) (χ : DirichletCharacter ℂ m) (s : ℂ),
      2≤y → 3/4≤s.re →
      ‖smoothCharacterLogSlope y χ s‖≤‖smoothCharacterMangoldtMoment y χ s‖+C := by
  obtain ⟨C,hC,hP⟩ := smoothCharacterLogSlope_prime_error
  obtain ⟨D,hD,hM⟩ := smoothCharacterMangoldtMoment_prime_error
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro y m χ s hy hs
  let P := smoothCharacterPrimeLogMoment y χ s
  let M := smoothCharacterMangoldtMoment y χ s
  let A := smoothCharacterLogSlope y χ s
  change ‖A‖≤‖M‖+(C+D)
  calc
    _ = ‖(A+P)-P‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖A+P‖+‖P‖ := norm_sub_le _ _
    _ ≤ C+(‖M‖+D) := by
      apply add_le_add (hP y m χ s hs)
      calc
        _ = ‖M-(M-P)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖M‖+‖M-P‖ := norm_sub_le _ _
        _ ≤ ‖M‖+D := add_le_add_right (hM y m χ s hy hs) _
    _ = _ := by ring

end
end Patience.Sharp
