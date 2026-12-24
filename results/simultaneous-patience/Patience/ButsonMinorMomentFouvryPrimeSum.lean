module
public import Patience.ButsonMinorMomentFouvryScale
public import Patience.ButsonMinorMomentFouvryAbel

/-! The actual prime and dyadic sums in Fouvry–Tenenbaum §9. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The exact finite harmonic/logarithmic scale before replacing it by
log³(qX) in the source bound. -/
def fouvrySumFactor (X : ℕ) (T : ℝ) : ℝ :=
  (1+2*∑ j∈Icc 1 X, 1/(j:ℝ)) * (((⌊T⌋₊:ℕ).log2+1:ℕ):ℝ)

private theorem fouvryPrimeRows_scale {X p a q : ℕ} (hp : 0<p) (hq : 0<q)
    (ha : a.Coprime q) (y : ℝ) {T : ℝ} (hT : 1≤T)
    (hTX : T*T=X) (hpT : (p:ℝ)≤T) :
    let D := fouvryReducedDenominator p q
    (∑ m∈Icc 1 ⌊T⌋₊, ‖∑ h∈range (fouvryShellLength X p y T m),
      fouvryShellCoeff X p y h * smoothCircleChar (((m*p*h:ℕ):ℝ)*(a:ℝ)/(q:ℝ))‖) ≤
      fouvrySumFactor X T*(2*(X:ℝ)/p)*Real.sqrt (1/(D:ℝ)+2*p/T+T*p/X+D*p/X) := by
  let D := fouvryReducedDenominator p q
  let K := (1+2*∑ j∈Icc 1 X, 1/(j:ℝ))*(2*(X:ℝ)/p)*
    Real.sqrt (1/(D:ℝ)+2*p/T+T*p/X+D*p/X)
  have hK : 0≤K := by dsimp [K]; positivity
  have hFloor : 0<⌊T⌋₊ := Nat.le_floor (n:=1) (by exact_mod_cast hT)
  rw [fouvryRationalShell_dyadic_sum]
  calc
    _ ≤ ∑ _j∈range ((⌊T⌋₊:ℕ).log2+1), K := by
      refine sum_le_sum (fun j hj => ?_)
      let B : ℕ := 2^j
      have hBT : (B:ℝ)≤T := by
        have hB : B≤⌊T⌋₊ := (Nat.le_log2 hFloor.ne').mp (Nat.le_of_lt_succ (mem_range.mp hj))
        exact (by exact_mod_cast hB : (B:ℝ)≤⌊T⌋₊).trans (Nat.floor_le (by linarith))
      have hp0 : (0:ℝ)≤p := by positivity
      have hpB : B*p≤X := by
        have he : (B:ℝ)*p≤T*T := mul_le_mul hBT hpT hp0 (by linarith)
        rw [hTX] at he
        exact_mod_cast he
      by_cases hlarge : T<((2*B*p:ℕ):ℝ)
      · exact fouvryRationalShell_source_scale hp (show 0<B from pow_pos (by decide) _) hq ha y hBT hlarge hpB
      · change fouvryRationalShell X p B B a q y T≤K
        rw [fouvryRationalShell_zero_of_below X p B a q y T (le_of_not_gt hlarge)]
        exact hK
    _ = _ := by
      simp only [sum_const,card_range,nsmul_eq_mul,fouvrySumFactor,K]
      ring

private theorem fouvryReducedDenominator_branch {p q : ℕ} (hp : p.Prime) :
    fouvryReducedDenominator p q = if p∣q then q/p else q := by
  by_cases h : p∣q
  · simp [fouvryReducedDenominator,h,Nat.gcd_eq_left h]
  · have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr h
    have hg : p.gcd q=1 := hc
    simp [fouvryReducedDenominator,h,hg]

/-- All of the actual truncated rational-wave rows are bounded by the
paper's common square-root scale and the literal two prime weights.
This is the finite version of (9.4), prior to the logarithm estimates. -/
theorem fouvryUpperRational_bound {X a q : ℕ} (hq : 0<q) (ha : a.Coprime q)
    {y T : ℝ} (hT : 1≤T) (hTX : T*T=X) (hy : 0≤y) (hyT : y≤T) :
    ‖∑ n∈(friables X y).filter (fun n : ℕ => T<(n:ℝ)),
      smoothCircleChar ((n:ℝ)*(a:ℝ)/(q:ℝ))‖ ≤
      fouvrySumFactor X T*(2*(X:ℝ))*
        (∑ p∈fouvryPrimeIndices X y, if p∣q then 1/Real.sqrt (p:ℝ) else 1/(p:ℝ)) *
        Real.sqrt (1/(q:ℝ)+3*y/T+q*y/X) := by
  let W := Real.sqrt (1/(q:ℝ)+3*y/T+q*y/X)
  let C := fouvrySumFactor X T*(2*(X:ℝ))
  let w (p : ℕ) := if p∣q then 1/Real.sqrt (p:ℝ) else 1/(p:ℝ)
  have hC : 0≤C := by
    unfold C fouvrySumFactor
    have hsum : 0≤∑ j∈Icc 1 X, (1:ℝ)/j := sum_nonneg (fun _ _ => by positivity)
    positivity
  have ht : 0<T := by linarith
  have hX0 : (0:ℝ)<X := by rw [←hTX]; positivity
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hT1 : ⌊T⌋₊≤X := by
    have hh : T≤X := by rw [←hTX]; nlinarith
    exact_mod_cast (Nat.floor_le (by linarith : 0≤T)).trans hh
  rw [fouvryRationalUpper_eq_rows X y T a q hT]
  refine (norm_sum_le _ _).trans ?_
  have hterm (p : ℕ) (hp : p∈fouvryPrimeIndices X y) :
      ‖∑ m∈Icc 1 X, ∑ h∈range (fouvryShellLength X p y T m),
          fouvryShellCoeff X p y h * smoothCircleChar (((m*p*h:ℕ):ℝ)*(a:ℝ)/(q:ℝ))‖
        ≤ C*w p*W := by
    obtain ⟨_,hp',hpy⟩ := mem_filter.mp hp
    have hp0 : (0:ℝ)<p := by exact_mod_cast hp'.pos
    let D := fouvryReducedDenominator p q
    have hD : (0:ℝ)<D := by exact_mod_cast fouvryReducedDenominator_pos (p:=p) hq
    let g (m : ℕ) := ‖∑ h∈range (fouvryShellLength X p y T m),
      fouvryShellCoeff X p y h * smoothCircleChar (((m*p*h:ℕ):ℝ)*(a:ℝ)/(q:ℝ))‖
    refine (norm_sum_le _ _).trans ?_
    change (∑ m∈Icc 1 X, g m)≤_
    have hg : (∑ m∈Icc 1 ⌊T⌋₊, g m) = ∑ m∈Icc 1 X, g m := by
      apply sum_subset (Icc_subset_Icc_right hT1)
      intro m hm hm'
      have hmT : ⌊T⌋₊<m := by
        have h1 := (mem_Icc.mp hm).1
        by_contra! hh
        exact hm' (mem_Icc.mpr ⟨h1,hh⟩)
      have hh : T<(m:ℝ) := (Nat.floor_lt (by linarith)).mp hmT
      have hfalse : ¬ (m∈friables X y ∧ (m:ℝ)≤T ∧ T<((m*p:ℕ):ℝ) ∧ m.maxPrimeFac≤p) :=
        fun h => (not_le_of_gt hh) h.2.1
      simp only [g,fouvryShellLength,ite_eq_right hfalse,range_zero,sum_empty,norm_zero]
    rw [←hg]
    refine (fouvryPrimeRows_scale hp'.pos hq ha y hT hTX (hpy.trans hyT)).trans ?_
    have hdiv : T*(p:ℝ)/X=(p:ℝ)/T := by
      rw [←hTX]
      field_simp
    rw [hdiv]
    have hcoef : 0≤fouvrySumFactor X T*(2*(X:ℝ)/p) := by
      have he : fouvrySumFactor X T*(2*(X:ℝ)/p)=C/p := by dsimp [C]; ring
      rw [he]
      positivity
    by_cases hdivp : p∣q
    · have hD' : D=q/p := by simp [D,fouvryReducedDenominator_branch hp',hdivp]
      have hmul : (D:ℝ)*p=q := by rw [hD']; exact_mod_cast Nat.div_mul_cancel hdivp
      have h1 : 1/(D:ℝ)=(p:ℝ)/q := by rw [←hmul]; field_simp
      have hroot : 1/(D:ℝ)+2*p/T+p/T+D*p/X ≤
          (p:ℝ)*(1/(q:ℝ)+3*y/T+q*y/X) := by
        rw [h1,hmul]
        have hp1 : (1:ℝ)≤p := by exact_mod_cast hp'.pos
        have hy1 : (1:ℝ)≤y := hp1.trans hpy
        have hpTT : (p:ℝ)/T≤p*(y/T) := calc
          _ = ((p:ℝ)/T)*1 := by ring
          _ ≤ ((p:ℝ)/T)*y := mul_le_mul_of_nonneg_left hy1 (div_nonneg hp0.le ht.le)
          _ = _ := by ring
        have hqY : (q:ℝ)/X≤p*(q*y/X) := calc
          _ = ((q:ℝ)/X)*1 := by ring
          _ ≤ ((q:ℝ)/X)*(p*y) := mul_le_mul_of_nonneg_left
            (one_le_mul_of_one_le_of_one_le hp1 hy1) (div_nonneg hq0.le hX0.le)
          _ = _ := by ring
        calc
          _ = (p:ℝ)/q + 3*((p:ℝ)/T) + (q:ℝ)/X := by ring
          _ ≤ (p:ℝ)/q + 3*(p*(y/T)) + p*(q*y/X) :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpTT (by norm_num))) hqY
          _ = _ := by ring
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hroot) hcoef).trans_eq ?_
      rw [Real.sqrt_mul hp0.le]
      dsimp [C,W,w]
      rw [ite_eq_left hdivp]
      have hsq : Real.sqrt (p:ℝ) ^ 2=p := Real.sq_sqrt hp0.le
      have hs0 : 0<Real.sqrt (p:ℝ) := Real.sqrt_pos.2 hp0
      field_simp
      linear_combination (fouvrySumFactor X T) * hsq
    · have hD' : D=q := by simp [D,fouvryReducedDenominator_branch hp',hdivp]
      have hroot : 1/(D:ℝ)+2*p/T+p/T+D*p/X ≤ 1/(q:ℝ)+3*y/T+q*y/X := by
        rw [hD']
        have h1 := div_le_div_of_nonneg_right hpy ht.le
        have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpy hq0.le) hX0.le
        calc
          _ = (1:ℝ)/q + 3*((p:ℝ)/T) + (q:ℝ)*p/X := by ring
          _ ≤ (1:ℝ)/q + 3*(y/T) + (q:ℝ)*y/X :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by norm_num))) h2
          _ = _ := by ring
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hroot) hcoef).trans_eq ?_
      simp only [C,W,w,ite_eq_right hdivp]
      ring
  calc
    _ ≤ ∑ p∈fouvryPrimeIndices X y, C*w p*W := sum_le_sum hterm
    _ = _ := by rw [←Finset.sum_mul,←Finset.mul_sum]

end
end Patience.Sharp
