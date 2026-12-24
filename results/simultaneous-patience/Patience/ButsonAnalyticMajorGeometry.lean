module
public import Patience.ButsonAnalyticArcs
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Finite disjoint major arcs in the source interval convention

For 2Q² < N the completed interval arcs of §8.1 are pairwise disjoint.
We distinguish the overall cutoff Q from the pointwise approximation
height q(1+|δ|N); the latter is at most 2Q, not necessarily Q. -/

@[expose] public section
namespace Patience.Sharp
open Set Finset MeasureTheory
noncomputable section

def smoothMajorCenters (Q : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.range (⌊Q⌋₊+1)) ×ˢ (Finset.range (⌊Q⌋₊+1))).filter
    (fun i => 0 < i.1 ∧ (i.1 : ℝ)≤Q ∧ i.2 ≤ i.1 ∧ i.2.Coprime i.1)

theorem mem_smoothMajorCenters {Q : ℝ} (hQ : 0≤Q) (i : ℕ × ℕ) :
    i ∈ smoothMajorCenters Q ↔ 0 < i.1 ∧ (i.1 : ℝ)≤Q ∧ i.2 ≤ i.1 ∧ i.2.Coprime i.1 := by
  classical
  rcases i with ⟨q,a⟩
  simp only [smoothMajorCenters,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    have hi := (Nat.le_floor_iff hQ).2 h.2.1
    exact ⟨⟨by omega,by omega⟩,h⟩

theorem smoothMajorArcs_eq_biUnion (N : ℕ) {Q : ℝ} (hQ : 0≤Q) :
    smoothMajorArcs true N Q = ⋃ i ∈ smoothMajorCenters Q, smoothSourceArc N Q i.2 i.1 := by
  classical
  ext θ
  simp only [smoothMajorArcs,Set.mem_iUnion,mem_smoothMajorCenters hQ]
  constructor
  · rintro ⟨q,a,h⟩
    split at h
    next hc =>
      obtain ⟨hq,hqQ,ha,hcop⟩ := hc
      have ha' : a≤q := by rcases ha with ha | ⟨_,ha⟩ <;> omega
      exact ⟨(q,a),⟨hq,hqQ,ha',hcop⟩,h⟩
    next => exact False.elim h
  · rintro ⟨⟨q,a⟩,⟨hq,hqQ,ha,hcop⟩,h⟩
    refine ⟨q,a,?_⟩
    have he : a<q ∨ True ∧ a=q := by
      rcases lt_or_eq_of_le ha with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨True.intro,heq⟩
    rwa [ite_eq_left ⟨hq,hqQ,he,hcop⟩]

theorem smoothSourceArc_height {N a q : ℕ} {Q θ : ℝ} (hN : 0<N)
    (hq : 0<q) (hqQ : (q:ℝ)≤Q) (hθ : θ ∈ smoothSourceArc N Q a q) :
    (q:ℝ)*(1+|θ-(a:ℝ)/q| *(N:ℝ)) ≤ 2*Q := by
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have hh : |(q:ℝ)*θ-a| ≤ Q/(N:ℝ) := hθ.2
  have he : (q:ℝ)*|θ-(a:ℝ)/q| = |(q:ℝ)*θ-a| := by
    rw [← abs_of_pos hqR, ← abs_mul, abs_of_pos hqR]
    congr 1
    field_simp
  calc
    _ = (q:ℝ) + |(q:ℝ)*θ-a| *(N:ℝ) := by rw [mul_add,mul_one,← mul_assoc,he]
    _ ≤ (q:ℝ) + Q := by linarith only [(le_div_iff₀ hNR).mp hh]
    _ ≤ _ := by linarith

theorem smoothMajorCenters_pairwise_disjoint {N : ℕ} {Q : ℝ}
    (hN : 0<N) (hQ : 0≤Q) (hsep : 2*Q^2<(N:ℝ)) :
    Set.PairwiseDisjoint (↑(smoothMajorCenters Q) : Set (ℕ × ℕ))
      (fun i => smoothSourceArc N Q i.2 i.1) := by
  rintro ⟨q,a⟩ hqa ⟨r,b⟩ hrb hne
  apply Set.disjoint_left.mpr
  intro θ hθq hθr
  obtain ⟨hq,hqQ,_,hca⟩ := (mem_smoothMajorCenters hQ (q,a)).mp hqa
  obtain ⟨hr,hrQ,_,hcb⟩ := (mem_smoothMajorCenters hQ (r,b)).mp hrb
  have hq0 : (0:ℝ)≤q := by positivity
  have hr0 : (0:ℝ)≤r := by positivity
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hθq' : |(q:ℝ)*θ-a| ≤ Q/(N:ℝ) := hθq.2
  have hθr' : |(r:ℝ)*θ-b| ≤ Q/(N:ℝ) := hθr.2
  have hd : |(a:ℝ)*r-(b:ℝ)*q| < 1 := by
    calc
      _ = |(q:ℝ)*((r:ℝ)*θ-b) + -((r:ℝ)*((q:ℝ)*θ-a))| := by congr 1; ring
      _ ≤ |(q:ℝ)*((r:ℝ)*θ-b)| + |-((r:ℝ)*((q:ℝ)*θ-a))| := abs_add_le _ _
      _ ≤ (q:ℝ)*(Q/N)+(r:ℝ)*(Q/N) := by
        rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg hq0,abs_of_nonneg hr0]
        exact add_le_add (mul_le_mul_of_nonneg_left hθr' hq0)
          (mul_le_mul_of_nonneg_left hθq' hr0)
      _ ≤ 2*Q^2/(N:ℝ) := by
        have hrad : 0≤Q/(N:ℝ) := div_nonneg hQ hNr.le
        have hq' := mul_le_mul_of_nonneg_right hqQ hrad
        have hr' := mul_le_mul_of_nonneg_right hrQ hrad
        calc
          _ ≤ Q*(Q/N)+Q*(Q/N) := add_le_add hq' hr'
          _ = _ := by ring
      _ < 1 := (div_lt_one hNr).2 hsep
  have hInteger : |(a:ℤ)*r-(b:ℤ)*q| < (1:ℤ) := by exact_mod_cast hd
  have he : a*r=b*q := by
    have hnon := abs_nonneg ((a:ℤ)*r-(b:ℤ)*q)
    have hzabs : |(a:ℤ)*r-(b:ℤ)*q|=0 := by omega
    have hZ := abs_eq_zero.mp hzabs
    exact_mod_cast sub_eq_zero.mp hZ
  have hdq : q∣r :=
    (hca.symm.dvd_mul_left).mp (he ▸ dvd_mul_left q b)
  have hdr : r∣q :=
    (hcb.symm.dvd_mul_left).mp (he ▸ dvd_mul_left r a)
  have hqr : q=r := Nat.dvd_antisymm hdq hdr
  subst r
  have hab := Nat.eq_of_mul_eq_mul_right hq he
  exact hne (Prod.ext rfl hab)

/-- Integration over the exact completed major union is the sum of the
actual restricted integrals. No pointwise approximation is assumed. -/
theorem smoothMajor_integral_finset {N : ℕ} (y : ℝ) {Q : ℝ}
    (hN : 0<N) (hQ : 0≤Q) (hsep : 2*Q^2<(N:ℝ)) :
    (∫ θ in smoothMajorArcs true N Q, smoothCircleIntegrand N y θ) =
      ∑ i ∈ smoothMajorCenters Q,
        ∫ θ in smoothSourceArc N Q i.2 i.1, smoothCircleIntegrand N y θ := by
  rw [smoothMajorArcs_eq_biUnion N hQ]
  apply integral_biUnion_finset
  · intro i _
    exact measurableSet_smoothSourceArc N Q i.2 i.1
  · exact smoothMajorCenters_pairwise_disjoint hN hQ hsep
  · intro i _
    exact ((continuous_smoothCircleIntegrand N y).continuousOn.integrableOn_Icc).mono_set
      (inter_subset_left.trans Ico_subset_Icc_self)

end
end Patience.Sharp
