module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Floor.Semiring

/-! # The actual finite-prime saddle equation (2.1)

The cutoff in Drappeau–Shao is real and inclusive. The positive root
exists and is unique for x>1 and y≥2, without a prime-distribution
estimate. Size bounds come from comparison or separate estimates. -/

@[expose] public section
namespace Patience.Sharp
open Real Set Finset Filter
open scoped Topology
noncomputable section

def saddlePrimes (y : ℝ) : Finset ℕ := (Finset.range (⌊y⌋₊+1)).filter Nat.Prime

theorem mem_saddlePrimes {y : ℝ} {p : ℕ} :
    p ∈ saddlePrimes y ↔ p.Prime ∧ (p:ℝ)≤y := by
  simp only [saddlePrimes,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨hp,(Nat.le_floor_iff' hp.ne_zero).mp h⟩
  · rintro ⟨hp,h⟩
    exact ⟨(Nat.le_floor_iff' hp.ne_zero).mpr h,hp⟩

/-- The left-hand side of the source's actual saddle equation. -/
def saddlePrimeSum (y a : ℝ) : ℝ :=
  ∑ p ∈ saddlePrimes y, log (p:ℝ)/((p:ℝ)^a - 1)

private theorem saddle_den_pos {y a : ℝ} {p : ℕ} (hp : p ∈ saddlePrimes y)
    (ha : 0<a) : 0 < (p:ℝ)^a-1 := by
  rw [sub_pos]
  apply one_lt_rpow
  exact_mod_cast (mem_saddlePrimes.mp hp).1.one_lt
  exact ha

theorem saddlePrimeSum_continuousOn (y : ℝ) :
    ContinuousOn (saddlePrimeSum y) (Ioi 0) := by
  unfold saddlePrimeSum
  apply continuousOn_finsetSum
  intro p hp
  have hn : (p:ℝ)≠0 := by exact_mod_cast (mem_saddlePrimes.mp hp).1.ne_zero
  exact continuousOn_const.div
    ((continuous_const_rpow hn).continuousOn.sub continuousOn_const)
    (fun a ha => (saddle_den_pos hp ha).ne')

theorem saddlePrimeSum_strictAntiOn {y : ℝ} (hy : 2≤y) :
    StrictAntiOn (saddlePrimeSum y) (Ioi 0) := by
  intro a ha b hb hab
  unfold saddlePrimeSum
  have hterm (p : ℕ) (hp : p∈saddlePrimes y) :
      log (p:ℝ)/((p:ℝ)^b - 1) < log (p:ℝ)/((p:ℝ)^a - 1) := by
    have hp1 : (1:ℝ)<p := by exact_mod_cast (mem_saddlePrimes.mp hp).1.one_lt
    apply div_lt_div_of_pos_left (log_pos hp1) (saddle_den_pos hp ha)
    exact sub_lt_sub_right (rpow_lt_rpow_of_exponent_lt hp1 hab) 1
  exact Finset.sum_lt_sum (fun p hp => (hterm p hp).le)
    ⟨2, mem_saddlePrimes.mpr ⟨Nat.prime_two,hy⟩,
      hterm 2 (mem_saddlePrimes.mpr ⟨Nat.prime_two,hy⟩)⟩

theorem saddlePrimeSum_tendsto_atTop (y : ℝ) :
    Tendsto (saddlePrimeSum y) atTop (𝓝 0) := by
  unfold saddlePrimeSum
  have h (p : ℕ) (hp : p∈saddlePrimes y) :
      Tendsto (fun a : ℝ => log (p:ℝ)/((p:ℝ)^a - 1)) atTop (𝓝 0) := by
    have hp1 : (1:ℝ)<p := by exact_mod_cast (mem_saddlePrimes.mp hp).1.one_lt
    have hd : Tendsto (fun a : ℝ => (p:ℝ)^a-1) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ)
        (tendsto_rpow_atTop_of_base_gt_one _ hp1)
    exact Tendsto.div_atTop (tendsto_const_nhds (x:=log (p:ℝ))) hd
  simpa using tendsto_finsetSum (saddlePrimes y) h

theorem existsUnique_saddle {x y : ℝ} (hx : 1<x) (hy : 2≤y) :
    ∃! a : ℝ, 0<a ∧ saddlePrimeSum y a=log x := by
  let L := log x
  let c := log (2:ℝ)
  have hL : 0<L := log_pos hx
  have hc : 0<c := log_pos (by norm_num)
  let a := log (1+c/(L+1))/c
  have ha : 0<a := div_pos (log_pos (by
    have := div_pos hc (by positivity : 0<L+1)
    linarith)) hc
  have he : (2:ℝ)^a=1+c/(L+1) := by
    dsimp only [a]
    rw [rpow_def_of_pos (by norm_num),mul_comm,div_mul_cancel₀ _ hc.ne',
      exp_log (by positivity)]
  have htwo : 2 ∈ saddlePrimes y := mem_saddlePrimes.mpr ⟨Nat.prime_two,hy⟩
  have hlower : L < saddlePrimeSum y a := by
    have hterm : log (2:ℝ)/((2:ℝ)^a-1)=L+1 := by
      rw [he]
      change c/(1+c/(L+1)-1)=L+1
      rw [show 1+c/(L+1)-1=c/(L+1) by ring,div_div_eq_mul_div,
        mul_comm c (L+1),mul_div_cancel_right₀ _ hc.ne']
    have hsum := Finset.single_le_sum
      (f:=fun p : ℕ => log (p:ℝ)/((p:ℝ)^a-1))
      (fun p hp => div_nonneg (log_nonneg (by exact_mod_cast (mem_saddlePrimes.mp hp).1.one_lt.le))
        (saddle_den_pos hp ha).le) htwo
    change _ ≤ saddlePrimeSum y a at hsum
    norm_num only [Nat.cast_ofNat] at hsum
    linarith [hterm,hsum]
  obtain ⟨b,hb₁,hb₂⟩ :=
    ((eventually_ge_atTop a).and ((saddlePrimeSum_tendsto_atTop y).eventually_lt_const hL)).exists
  have hcont : ContinuousOn (saddlePrimeSum y) (Icc a b) :=
    (saddlePrimeSum_continuousOn y).mono fun _ ht => ha.trans_le ht.1
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc' hb₁ hcont ⟨hb₂.le,hlower.le⟩
  refine ⟨t,⟨ha.trans_le ht.1,heq⟩,?_⟩
  intro b hb
  exact (saddlePrimeSum_strictAntiOn hy).injOn hb.1 (ha.trans_le ht.1) (hb.2.trans heq.symm)

/-- The actual positive solution to (2.1), with a zero convention only
outside the range where the preceding result supplies the solution. -/
def smoothSaddle (x y : ℝ) : ℝ := by
  classical
  exact if h : 1<x ∧ 2≤y then (existsUnique_saddle h.1 h.2).exists.choose else 0

theorem smoothSaddle_spec {x y : ℝ} (hx : 1<x) (hy : 2≤y) :
    0 < smoothSaddle x y ∧ saddlePrimeSum y (smoothSaddle x y)=log x := by
  have h : 1<x ∧ 2≤y := ⟨hx,hy⟩
  simpa only [smoothSaddle,dite_eq_left h] using
    (existsUnique_saddle h.1 h.2).exists.choose_spec

theorem le_smoothSaddle_iff {x y a : ℝ} (hx : 1<x) (hy : 2≤y) (ha : 0<a) :
    a ≤ smoothSaddle x y ↔ log x ≤ saddlePrimeSum y a := by
  let s := smoothSaddle x y
  have hs := smoothSaddle_spec hx hy
  rw [← hs.2]
  constructor
  · intro h
    exact (saddlePrimeSum_strictAntiOn hy).antitoneOn ha hs.1 h
  · intro h
    by_contra! h'
    exact (not_lt_of_ge h) ((saddlePrimeSum_strictAntiOn hy) hs.1 ha h')

def saddleCutoff (κ N : ℕ) : ℝ := (log (N:ℝ))^κ

theorem saddleCutoff_admissible {κ : ℕ} (hκ : 0<κ) :
    ∀ᶠ N : ℕ in atTop, 2≤saddleCutoff κ N ∧ saddleCutoff κ N≤(N:ℝ) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := tendsto_log_atTop.comp hN
  have hb := (isLittleO_log_rpow_rpow_atTop (κ:ℝ) (show (0:ℝ)<1 by norm_num)).bound
    (c:=1) (by norm_num)
  filter_upwards [hlog.eventually_ge_atTop 2,hN.eventually hb,eventually_ge_atTop (2:ℕ)]
    with n hlogn hbn hn
  have hg : 0≤log (n:ℝ) := (by norm_num : (0:ℝ)≤2).trans hlogn
  constructor
  · exact hlogn.trans (le_self_pow₀ (by linarith) hκ.ne')
  · simpa [saddleCutoff,Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,
      abs_of_nonneg hg] using hbn

/-- The actual saddle equation at all sufficiently large members of the
polylogarithmic family, without an asymptotic premise. -/
theorem smoothSaddle_polylog_spec {κ : ℕ} (hκ : 0<κ) :
    ∀ᶠ n : ℕ in atTop, 0<smoothSaddle n (saddleCutoff κ n) ∧
      saddlePrimeSum (saddleCutoff κ n) (smoothSaddle n (saddleCutoff κ n))=log (n:ℝ) := by
  filter_upwards [saddleCutoff_admissible hκ,eventually_ge_atTop (2:ℕ)] with n hn hx
  exact smoothSaddle_spec (by exact_mod_cast (show 1<n by omega)) hn.1

/-- The scalar comparison term in Drappeau–Shao (2.2), before the
external Hildebrand–Tenenbaum asymptotic is applied. -/
def saddleHTPolylogModel (κ N : ℕ) : ℝ :=
  log (1+saddleCutoff κ N/log (N:ℝ))/log (saddleCutoff κ N)

theorem saddleHTPolylogModel_tendsto {κ : ℕ} (hκ : 1<κ) :
    Tendsto (saddleHTPolylogModel κ) atTop (𝓝 (1-1/(κ:ℝ))) := by
  let v (n : ℕ) := log (n:ℝ)
  let J (n : ℕ) := (κ:ℝ)*log (v n)
  let E (n : ℕ) := log (1+(v n ^ (κ-1))⁻¹)
  have hv : Tendsto v atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hk : 0<(κ:ℝ) := by exact_mod_cast (show 0<κ by omega)
  have hj : Tendsto J atTop atTop := (tendsto_log_atTop.comp hv).const_mul_atTop hk
  have hsmall : Tendsto (fun n => E n/J n) atTop (𝓝 0) := by
    have hbig : Tendsto (fun n => log (2:ℝ)/J n) atTop (𝓝 0) :=
      Tendsto.div_atTop (tendsto_const_nhds (x:=log (2:ℝ))) hj
    apply squeeze_zero' _ _ hbig
    · filter_upwards [hv.eventually_ge_atTop 1,hj.eventually_ge_atTop 1] with n hn hj'
      apply div_nonneg _ (zero_le_one.trans hj')
      exact log_nonneg (by have := inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hn) (κ-1)); linarith)
    · filter_upwards [hv.eventually_ge_atTop 1,hj.eventually_ge_atTop 1] with n hn hj'
      apply div_le_div_of_nonneg_right _ (zero_le_one.trans hj')
      have hw : 1≤v n^(κ-1) := one_le_pow₀ hn
      have hwi : 0≤(v n^(κ-1))⁻¹ := inv_nonneg.mpr (zero_le_one.trans hw)
      exact log_le_log (by linarith : 0<1+(v n^(κ-1))⁻¹) (by linarith [inv_le_one_of_one_le₀ hw])
  have ht := (tendsto_const_nhds (x:=1-1/(κ:ℝ))).add hsmall
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [hv.eventually_gt_atTop 1] with n hvn
  have hpos : 0<v n := zero_lt_one.trans hvn
  have hP : 0<v n^(κ-1) := pow_pos hpos _
  have hD : 0<log (v n) := log_pos hvn
  have hkn : κ-1+1=κ := by omega
  have hx : saddleCutoff κ n/log (n:ℝ) = v n^(κ-1) := by
    change v n^κ/v n=v n^(κ-1)
    conv_lhs => rw [← hkn,pow_succ,mul_div_cancel_right₀ _ hpos.ne']
  have hh : log (1+saddleCutoff κ n/log (n:ℝ)) = ((κ:ℝ)-1)*log (v n)+E n := by
    rw [hx, show 1+v n^(κ-1)=v n^(κ-1)*(1+(v n^(κ-1))⁻¹) by field_simp; ring,
      log_mul hP.ne' (by positivity),log_pow,Nat.cast_sub (by omega : 1≤κ),Nat.cast_one]
  have hh' : log (saddleCutoff κ n)=J n := by
    change log (v n^κ) = (κ:ℝ)*log (v n)
    rw [log_pow]
  unfold saddleHTPolylogModel
  rw [hh,hh']
  dsimp only [J]
  field_simp

/-- The exact analytic input furnished by Hildebrand–Tenenbaum Theorem
2(i), equation (2.4), restricted to this polylogarithmic family.
This proposition records the input; it is not assumed by any instance. -/
def SaddleHTPolylog (κ : ℕ) : Prop :=
  Tendsto (fun n : ℕ => smoothSaddle n (saddleCutoff κ n)/saddleHTPolylogModel κ n) atTop (𝓝 1)

/-- The scalar polylogarithmic limit printed immediately after (2.2),
deduced from the named external saddle-point estimate. -/
theorem smoothSaddle_polylog_tendsto_of_HT {κ : ℕ} (hκ : 1<κ) (h : SaddleHTPolylog κ) :
    Tendsto (fun n : ℕ => smoothSaddle n (saddleCutoff κ n)) atTop (𝓝 (1-1/(κ:ℝ))) := by
  have hs : 0<1-1/(κ:ℝ) := by
    have hk : (1:ℝ)<κ := by exact_mod_cast hκ
    rw [sub_pos,div_lt_one (by positivity)]
    exact hk
  have hM := saddleHTPolylogModel_tendsto hκ
  have hh := h.mul hM
  simp only [one_mul] at hh
  apply hh.congr'
  filter_upwards [hM.eventually_const_lt hs] with n hn
  exact div_mul_cancel₀ _ hn.ne'

/-- The uniform compact range used by the degree-one three-summand
archimedean and local-factor arguments. The HT estimate remains explicit. -/
theorem smoothSaddle_polylog_compact_of_HT {κ : ℕ} (hκ : 3<κ) (h : SaddleHTPolylog κ) :
    ∃ a : ℝ, 2/3<a ∧ ∀ᶠ n : ℕ in atTop, a≤smoothSaddle n (saddleCutoff κ n) ∧
      smoothSaddle n (saddleCutoff κ n)≤1 := by
  let L : ℝ := 1-1/(κ:ℝ)
  have hk : (3:ℝ)<κ := by exact_mod_cast hκ
  have hk0 : (0:ℝ)<κ := by linarith
  have hL : 2/3<L := by
    have hh : 1/(κ:ℝ)<1/3 := (div_lt_iff₀ hk0).mpr (by linarith)
    dsimp [L]
    linarith
  have hL1 : L<1 := by dsimp [L]; linarith [div_pos (one_pos) hk0]
  let a : ℝ := (2/3+L)/2
  have ha : 2/3<a := by dsimp [a]; linarith
  have haL : a<L := by dsimp [a]; linarith
  have ht := smoothSaddle_polylog_tendsto_of_HT (by omega : 1<κ) h
  exact ⟨a,ha,by
    filter_upwards [ht.eventually_const_lt haL, ht.eventually_lt_const hL1] with n hn hn'
    exact ⟨hn.le,hn'.le⟩⟩

end
end Patience.Sharp
