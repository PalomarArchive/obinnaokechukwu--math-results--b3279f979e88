module
public import Patience.PrimitiveIntersection
public import Patience.PrimitiveSmallPrefix
public import Patience.PrimitiveLastVolumeAvailable
public import Patience.SharpInputs

/-! # The primitive rectangular matrix in the patience lower construction

The estimates on the real determinant and on modular rank use one signed matrix
and one draw. Their bad events need not be independent. -/

namespace Patience.Primitive
open Real Matrix Filter Topology Rates

/-- The constant portions are only the uniform-prime bound, the small-prime
prefix error and the last binary distance error; their sum is strictly below one. -/
public theorem eventually_joint_slack : ∀ᶠ h : ℕ in atTop,
    2/(h:ℝ)^3 + (1/2:ℝ)^64 + 64*((h:ℝ)⁻¹)^20 + supportFailure h + largeCurve h +
    (1/1000 + shortRemainder h) + (11/12 + 65/(h:ℝ)^7) < 1 := by
  have hz := tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)
  have hs (m : ℕ) (hm : m≠0) : ∀ᶠ h : ℕ in atTop, ((h:ℝ)⁻¹)^m≤1/100000 := by
    have H : Tendsto (fun h : ℕ => ((h:ℝ)⁻¹)^m) atTop (𝓝 0) := by simpa [hm] using hz.pow m
    exact H.eventually_le_const (by norm_num)
  filter_upwards [hs 3 (by decide),hs 7 (by decide),hs 20 (by decide),
    supportFailure_tendsto.eventually_le_const (by norm_num : (0:ℝ)<1/1000),
    largeCurve_tendsto.eventually_le_const (by norm_num : (0:ℝ)<1/1000),
    shortRemainder_tendsto.eventually_le_const (by norm_num : (0:ℝ)<1/1000)] with h h3 h7 h20 hS hL hR
  rw [div_eq_mul_inv 2,div_eq_mul_inv 65,← inv_pow,← inv_pow]
  norm_num at *
  linarith

/-- Source primitive rectangular matrix lemma: for every sufficiently large
available order and each allowed integer grid there is an actual integer
witness. No existence, modular-rank, or large-determinant input is assumed. -/
public theorem primitive_input : Patience.Sharp.PrimitiveInput := by
  classical
  let K : ℝ := 2^44
  obtain ⟨D,hD,hvol⟩ := last_volume_available K le_rfl
  obtain ⟨H,hH⟩ := eventually_atTop.1
    (hvol.and (eventually_room.and ((eventually_trial K le_rfl).and eventually_joint_slack)))
  refine ⟨D,hD,H,?_⟩
  intro h q hH' hh ha hq hlq
  obtain ⟨hW,hr,⟨hu,hu',heq⟩,hbudget⟩ := hH h hH'
  let u := trial K h
  have hunit : u≤1 := hu'.trans (by norm_num)
  obtain ⟨S,hSv⟩ := hW hh hu.le hunit ha
  let μ := experiment (s:=sparseCount h) (t:=binaryCount h) (f:=65) hh u hu.le hunit
  have hstage := stage_sizes hr
  have hk : (2:ℝ)^44*log h≤u*h := heq.le
  have hlow : 1024*log h≤u*h := (mul_le_mul_of_nonneg_right
    (by norm_num : (1024:ℝ)≤2^44) (zero_le_one.trans hr.logOne)).trans hk
  have hA := hSv q hq
  have hB := support_path_bound (t:=binaryCount h) (f:=65) hr.large hq hlq hstage.2.2.1 S u hu hu' hlow
  have hC := large_failure hr hq hlq S u hu hu' hk
  have hP := small_prime_prefix_probability (q:=q) hr S u hu hu' hk
  have hE := LastRank.small_primes_chronological (t:=binaryCount h) hh u hu.le hunit q S
  obtain ⟨x,hnv,hgood,hL,hshort,hwide⟩ := avoids_five μ _ _ _ _ _ hA hB hC hP hE hbudget
  let V := Upper.phi q h-D*log (2*(h:ℝ))*log (2*(h:ℝ)*q)
  have hn : (headMatrix (path q S x) h).det≠0 := fun e => hnv (Or.inl e)
  have hv : V≤log |((headMatrix (path q S x) h).det:ℝ)| := le_of_not_gt (fun e => hnv (Or.inr e))
  have h64 : 64≤h := by obtain ⟨ht,ht',_⟩ := hstage; omega
  exact primitive_witness_of_sample hr hq S x V hn hv
    (rank_from_events h64 hstage.2.2.2.1 S x hn hgood hL hshort hwide)

end Patience.Primitive
