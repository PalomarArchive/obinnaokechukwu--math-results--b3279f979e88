module
public import Patience.ButsonMajorWrappedCenter

/-! # Exact §8.1 finite reduction to centered rational arcs -/

@[expose] public section
namespace Patience.Sharp
open Set Finset MeasureTheory
noncomputable section

/-- The genuinely distinct reduced centers for a periodic integral. -/
def smoothMajorReducedCenters (Q : ℝ) : Finset (ℕ×ℕ) :=
  (smoothMajorCenters Q).erase (1,1)

theorem mem_smoothMajorReducedCenters {Q : ℝ} (hQ : 0≤Q) (q a : ℕ) :
    (q,a) ∈ smoothMajorReducedCenters Q ↔
      0<q ∧ (q:ℝ)≤Q ∧ a<q ∧ a.Coprime q := by
  rw [smoothMajorReducedCenters,mem_erase,mem_smoothMajorCenters hQ]
  constructor
  · rintro ⟨hne,hq,hqQ,ha,hco⟩
    refine ⟨hq,hqQ,lt_of_le_of_ne ha ?_,hco⟩
    intro he
    subst a
    have hh : q=1 := by simpa [Nat.Coprime] using hco
    exact hne (Prod.ext hh hh)
  · rintro ⟨hq,hqQ,ha,hco⟩
    exact ⟨fun hh => by cases hh; omega,hq,hqQ,ha.le,hco⟩

/-- One complete centered interval integral for a genuine reduced center. -/
def smoothMajorCenteredIntegral (N : ℕ) (y Q : ℝ) (q a : ℕ) : ℂ :=
  ∫ δ in Icc (-Q/((q:ℝ)*N)) (Q/((q:ℝ)*N)),
    smoothMajorNormalizedIntegrand N y ((a:ℝ)/q+δ)

theorem smoothMajorNormalized_integral_eq_centered_sum {N : ℕ} {Q : ℝ} (y : ℝ)
    (hN : 0<N) (hQ : 1≤Q) (hsep : 2*Q^2<(N:ℝ)) :
    (∫ θ in smoothMajorArcs true N Q, smoothMajorNormalizedIntegrand N y θ) =
      ∑ i ∈ smoothMajorReducedCenters Q, smoothMajorCenteredIntegral N y Q i.1 i.2 := by
  classical
  let f := smoothMajorNormalizedIntegrand N y
  let F (i : ℕ×ℕ) := ∫ θ in smoothSourceArc N Q i.2 i.1, f θ
  let G (i : ℕ×ℕ) := smoothMajorCenteredIntegral N y Q i.1 i.2
  let A := smoothMajorCenters Q
  let B := smoothMajorReducedCenters Q
  let T := B.erase (1,0)
  have hQ0 : 0≤Q := zero_le_one.trans hQ
  have hsmall : Q<(N:ℝ) := by
    have h : Q≤2*Q^2 := by nlinarith [mul_nonneg hQ0 (sub_nonneg.mpr hQ)]
    exact h.trans_lt hsep
  have h11 : (1,1) ∈ A := (mem_smoothMajorCenters hQ0 _).mpr
    ⟨by decide,by simpa using hQ,by decide,by decide⟩
  have h10 : (1,0) ∈ B := (mem_smoothMajorReducedCenters hQ0 1 0).mpr
    ⟨by decide,by simpa using hQ,by decide,by decide⟩
  have hcont : Continuous f := by
    have hw := continuous_smoothCircleWave N y
    unfold f smoothMajorNormalizedIntegrand smoothMajorNormalizedWave smoothCircleChar
    fun_prop
  have hF : (∫ θ in smoothMajorArcs true N Q, f θ) = ∑ i ∈ A, F i := by
    rw [smoothMajorArcs_eq_biUnion N hQ0]
    apply integral_biUnion_finset
    · intro i _
      exact measurableSet_smoothSourceArc N Q i.2 i.1
    · exact smoothMajorCenters_pairwise_disjoint hN hQ0 hsep
    · intro i _
      exact (hcont.continuousOn.integrableOn_Icc).mono_set (inter_subset_left.trans Ico_subset_Icc_self)
  have hEndpoint : F (1,0)+F (1,1)=G (1,0) := by
    simpa [F,G,f,smoothMajorCenteredIntegral] using smoothMajor_endpoint_eq_centered y hN hQ0 hsmall
  have hInterior (i : ℕ×ℕ) (hi : i∈T) : F i=G i := by
    obtain ⟨q,a⟩ := i
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
    obtain ⟨hq,_,haq,_⟩ := (mem_smoothMajorReducedCenters hQ0 q a).mp hmem
    have ha : 0<a := by
      by_contra! hz
      have ha0 : a=0 := Nat.eq_zero_of_le_zero hz
      subst a
      have hcop := ((mem_smoothMajorReducedCenters hQ0 q 0).mp hmem).2.2.2
      have hq1 : q=1 := by simpa [Nat.Coprime] using hcop
      exact hne (Prod.ext hq1 rfl)
    exact smoothMajor_interior_eq_centered y hN hQ0 hsmall ha haq
  change (∫ θ in smoothMajorArcs true N Q, f θ) = ∑ i ∈ B, G i
  rw [hF,← Finset.sum_erase_add _ _ h11]
  change (∑ i ∈ B, F i)+F (1,1)=_
  rw [← Finset.sum_erase_add _ _ h10,add_assoc,hEndpoint,← Finset.sum_erase_add B G h10]
  exact congrArg (fun z : ℂ => z+G (1,0)) (Finset.sum_congr rfl hInterior)

/-- A per-denominator reindexing of the literal reduced center sum. -/
theorem smoothMajorReducedCenters_sum (Q : ℝ) (hQ : 0≤Q) (F : ℕ → ℕ → ℂ) :
    (∑ i ∈ smoothMajorReducedCenters Q, F i.1 i.2) =
      ∑ q ∈ range (⌊Q⌋₊+1), ∑ a ∈ (range q).filter (fun a => a.Coprime q), F q a := by
  classical
  let L := ⌊Q⌋₊+1
  have hset : smoothMajorReducedCenters Q =
      ((range L) ×ˢ (range L)).filter (fun (i : ℕ × ℕ) => i.2 < i.1 ∧ i.2.Coprime i.1) := by
    ext ⟨q,a⟩
    rw [mem_smoothMajorReducedCenters hQ,mem_filter,mem_product]
    simp only [Finset.mem_range]
    constructor
    · rintro ⟨hq,hqQ,ha,hca⟩
      have hqL : q<L := by
        dsimp [L]
        exact Nat.lt_succ_of_le ((Nat.le_floor_iff hQ).mpr hqQ)
      exact ⟨⟨hqL,ha.trans hqL⟩,ha,hca⟩
    · rintro ⟨⟨hqL,_⟩,ha,hca⟩
      have hqQ := (Nat.le_floor_iff hQ).mp (Nat.le_of_lt_succ hqL)
      exact ⟨Nat.zero_lt_of_lt ha,hqQ,ha,hca⟩
  rw [hset,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_filter]
  have hs : Finset.range q ⊆ Finset.range L :=
    Finset.range_subset_range.mpr (Nat.le_of_lt (Finset.mem_range.mp hq))
  rw [← Finset.sum_subset hs (fun i _ hi => by
    have hn : ¬i<q := fun hh => hi (Finset.mem_range.mpr hh)
    simp [hn]) ]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range.mp hi, true_and]

/-- At positive modulus the actual primitive coefficient indexed by the
canonical numerator; zero modulus is given value zero. -/
def smoothMajorNatCoefficient (N q a : ℕ) (α y : ℝ) : ℂ :=
  if h : q=0 then 0 else
    letI : NeZero q := ⟨h⟩
    smoothModulusFrequencyTerm q N α y (a:ZMod q)

theorem smoothMajorNatCoefficient_eq_conductor (N q : ℕ) (α y : ℝ) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), smoothMajorNatCoefficient N q a α y) =
      smoothModulusConductor q N α y := by
  classical
  by_cases hq : q=0
  · simp [smoothMajorNatCoefficient,smoothModulusConductor,hq]
  let _ : NeZero q := ⟨hq⟩
  let F (a : ZMod q) := if IsUnit a then smoothModulusFrequencyTerm q N α y a else 0
  have hfin (x : Fin q) : ZMod.finEquiv q x = (x.val : ZMod q) := by
    cases q with
    | zero => exact x.elim0
    | succ q => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (q+1) x)).symm
  simp only [smoothModulusConductor,smoothMajorNatCoefficient,dite_eq_right hq,Finset.sum_filter]
  change (∑ a ∈ range q, if a.Coprime q then smoothModulusFrequencyTerm q N α y (a:ZMod q) else 0) =
    ∑ b : ZMod q, F b
  rw [← (ZMod.finEquiv q).toEquiv.sum_comp F, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro a _
  change _ = (if IsUnit (ZMod.finEquiv q a) then smoothModulusFrequencyTerm q N α y (ZMod.finEquiv q a) else 0)
  simp only [hfin,ZMod.isUnit_iff_coprime]

/-- The exact source truncated singular series on the same rational
centers used by the wrapped major union. -/
theorem smoothMajorReducedCoefficient_sum (N : ℕ) {Q : ℝ} (hQ : 0≤Q) (α y : ℝ) :
    (∑ i ∈ smoothMajorReducedCenters Q, smoothMajorNatCoefficient N i.1 i.2 α y) =
      ∑ q ∈ range (⌊Q⌋₊+1), smoothModulusConductor q N α y := by
  rw [smoothMajorReducedCenters_sum Q hQ (fun q a => smoothMajorNatCoefficient N q a α y)]
  simp only [smoothMajorNatCoefficient_eq_conductor]


end
end Patience.Sharp
