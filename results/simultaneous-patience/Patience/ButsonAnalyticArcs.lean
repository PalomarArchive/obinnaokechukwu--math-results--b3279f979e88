module
public import Patience.ButsonAnalyticCircle
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The exact §8 circle partition and combination of the arc estimates

Degree one, three summands, x=N.  Eq. (5.1) prints a<q; §8.1
also uses a=q, which contributes the endpoint 1/1 half-arc on [0,1).
Both conventions are explicit. The conditional combination uses
the completed §8.1 domains, never silently transfers the major estimate
from one set to another. -/

@[expose] public section
namespace Patience.Sharp
open Set MeasureTheory
noncomputable section

/-- A single source interval, restricted to the half-open circle. -/
def smoothSourceArc (N : ℕ) (Q : ℝ) (a q : ℕ) : Set ℝ :=
  Ico 0 1 ∩ {θ | |(q : ℝ)*θ-a| ≤ Q/(N : ℝ)}

/-- With endpoint=false this is the printed Eq. (5.1) on [0,1).
With endpoint=true, the extra reduced center 1/1 implements the
right endpoint used in §8.1. Both use genuine natural denominators. -/
def smoothMajorArcs (endpoint : Bool) (N : ℕ) (Q : ℝ) : Set ℝ :=
  ⋃ q : ℕ, ⋃ a : ℕ, if 0<q ∧ (q : ℝ)≤Q ∧
    (a<q ∨ (endpoint=true ∧ a=q)) ∧ a.Coprime q
    then smoothSourceArc N Q a q else ∅

/-- The actual complementary domain within one period. -/
def smoothMinorArcs (endpoint : Bool) (N : ℕ) (Q : ℝ) : Set ℝ :=
  Ico 0 1 \ smoothMajorArcs endpoint N Q

theorem measurableSet_smoothSourceArc (N : ℕ) (Q : ℝ) (a q : ℕ) :
    MeasurableSet (smoothSourceArc N Q a q) := by
  unfold smoothSourceArc
  refine measurableSet_Ico.inter (IsClosed.measurableSet ?_)
  exact isClosed_le (by fun_prop) continuous_const

theorem measurableSet_smoothMajorArcs (endpoint : Bool) (N : ℕ) (Q : ℝ) :
    MeasurableSet (smoothMajorArcs endpoint N Q) := by
  classical
  unfold smoothMajorArcs
  refine MeasurableSet.iUnion (fun q => MeasurableSet.iUnion (fun a => ?_))
  split
  · exact measurableSet_smoothSourceArc N Q a q
  · exact MeasurableSet.empty

theorem measurableSet_smoothMinorArcs (endpoint : Bool) (N : ℕ) (Q : ℝ) :
    MeasurableSet (smoothMinorArcs endpoint N Q) :=
  measurableSet_Ico.diff (measurableSet_smoothMajorArcs endpoint N Q)

theorem smoothMajorArcs_subset (endpoint : Bool) (N : ℕ) (Q : ℝ) :
    smoothMajorArcs endpoint N Q ⊆ Ico 0 1 := by
  classical
  intro θ h
  simp only [smoothMajorArcs, mem_iUnion] at h
  obtain ⟨q,a,h⟩ := h
  split at h
  · exact h.1
  · exact False.elim h

/-- The precise difference between the two printed numerator conventions. -/
theorem smoothMajorArcs_completed (N : ℕ) (Q : ℝ) (hQ : 1 ≤ Q) :
    smoothMajorArcs true N Q =
      smoothMajorArcs false N Q ∪ smoothSourceArc N Q 1 1 := by
  classical
  ext θ
  simp only [smoothMajorArcs, mem_iUnion, mem_union]
  constructor
  · rintro ⟨q,a,h⟩
    split at h
    next hg =>
      rcases hg with ⟨hq,hqQ,ha,hcop⟩
      rcases ha with ha | ⟨_,haeq⟩
      · exact Or.inl ⟨q,a,by rwa [ite_eq_left ⟨hq,hqQ,Or.inl ha,hcop⟩]⟩
      · subst a
        have hq1 : q = 1 := by simpa [Nat.Coprime] using hcop
        subst q
        exact Or.inr h
    next => exact False.elim h
  · rintro (⟨q,a,h⟩ | h)
    · split at h
      next hg =>
        rcases hg with ⟨hq,hqQ,ha,hcop⟩
        have ha' : a<q := by simpa using ha
        exact ⟨q,a,by rwa [ite_eq_left ⟨hq,hqQ,Or.inl ha',hcop⟩]⟩
      next => exact False.elim h
    · have hc : 0<(1:ℕ) ∧ ((1:ℕ):ℝ)≤Q ∧
          ((1:ℕ)<1 ∨ True ∧ (1:ℕ)=1) ∧ (1:ℕ).Coprime 1 :=
        ⟨by decide,by simpa using hQ,Or.inr ⟨True.intro,rfl⟩,by decide⟩
      exact ⟨1,1,by rwa [ite_eq_left hc]⟩

/-- When the scaled radius is below one, completing the right endpoint
is exactly the periodic union with the printed reduced centers a<q. -/
theorem smoothMajorArcs_completed_iff_periodic (N : ℕ) (Q θ : ℝ)
    (hQ : 1≤Q) (hsmall : Q/(N:ℝ)<1) :
    θ ∈ smoothMajorArcs true N Q ↔
      θ ∈ Ico (0:ℝ) 1 ∧ ∃ q a : ℕ, 0<q ∧ (q:ℝ)≤Q ∧ a<q ∧ a.Coprime q ∧
        ∃ z : ℤ, |(q:ℝ)*(θ+z)-a| ≤ Q/(N:ℝ) := by
  classical
  rw [smoothMajorArcs_completed N Q hQ]
  constructor
  · rintro (h | h)
    · simp only [smoothMajorArcs, mem_iUnion] at h
      obtain ⟨q,a,h⟩ := h
      split at h
      next hg =>
        obtain ⟨hq,hqQ,ha,hcop⟩ := hg
        have haq : a<q := by simpa using ha
        exact ⟨h.1,q,a,hq,hqQ,haq,hcop,0,by simpa using h.2⟩
      next => exact False.elim h
    · exact ⟨h.1,1,0,by decide,by simpa using hQ,by decide,by decide,-1,
        by
          have hh : |((1:ℕ):ℝ)*θ-((1:ℕ):ℝ)| ≤ Q/(N:ℝ) := h.2
          simpa [sub_eq_add_neg] using hh⟩
  · rintro ⟨hθ,q,a,hq,hqQ,ha,hcop,z,hz⟩
    have haR : (a:ℝ)<q := by exact_mod_cast ha
    have ha0 : (0:ℝ)≤a := by positivity
    have hqR : (0:ℝ)<q := by exact_mod_cast hq
    have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
    have hgap : (a:ℝ)+1≤q := by exact_mod_cast ha
    obtain ⟨hl,hu⟩ := abs_le.mp hz
    by_cases h0 : z=0
    · apply Or.inl
      simp only [smoothMajorArcs,mem_iUnion]
      refine ⟨q,a,?_⟩
      rw [ite_eq_left ⟨hq,hqQ,Or.inl ha,hcop⟩]
      exact ⟨hθ,by simpa [h0] using hz⟩
    by_cases hn : z= -1
    · have hza : a=0 := by
        by_contra! h
        have ha1 : (1:ℝ)≤a := by exact_mod_cast Nat.pos_of_ne_zero h
        rw [hn,Int.cast_neg,Int.cast_one] at hl
        have hpart := mul_neg_of_pos_of_neg hqR (show θ + -1<0 by linarith [hθ.2])
        linarith
      subst a
      have hqeq : q=1 := by simpa [Nat.Coprime] using hcop
      subst q
      exact Or.inr ⟨hθ,by simpa [hn,sub_eq_add_neg] using hz⟩
    have hh : 1≤z ∨ z≤ -2 := by omega
    rcases hh with hz' | hz'
    · have hzR : (1:ℝ)≤z := by exact_mod_cast hz'
      have hs : (1:ℝ)≤θ+z := by linarith [hθ.1]
      have hprod := mul_le_mul_of_nonneg_left hs hqR.le
      exfalso
      linarith
    · have hzR : (z:ℝ)≤ -2 := by exact_mod_cast hz'
      have hs : θ+z < -1 := by linarith [hθ.2]
      have hprod := mul_lt_mul_of_pos_left hs hqR
      exfalso
      linarith

/-- The actual unweighted ternary counting integrand. -/
def smoothCircleIntegrand (N : ℕ) (y θ : ℝ) : ℂ :=
  smoothCircleChar (-(N : ℝ)*θ) * (smoothCircleWave N y θ)^3

theorem continuous_smoothCircleWave (N : ℕ) (y : ℝ) : Continuous (smoothCircleWave N y) := by
  unfold smoothCircleWave smoothCircleChar
  fun_prop

theorem continuous_smoothCircleIntegrand (N : ℕ) (y : ℝ) :
    Continuous (smoothCircleIntegrand N y) := by
  unfold smoothCircleIntegrand smoothCircleChar
  have hw := continuous_smoothCircleWave N y
  fun_prop

private theorem smoothCircleIntegrableOn (N : ℕ) (y : ℝ) :
    IntegrableOn (smoothCircleIntegrand N y) (Ico 0 1) :=
  ((continuous_smoothCircleIntegrand N y).continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self

/-- Exact measurable-domain split of the actual count. No analytic estimates
or disjointness between the individual major intervals are assumed. -/
theorem smooth_triples_arc_partition (endpoint : Bool) (N : ℕ) (y Q : ℝ) :
    ((smoothTriples N y).card : ℂ) =
      (∫ θ in smoothMajorArcs endpoint N Q, smoothCircleIntegrand N y θ) +
      (∫ θ in smoothMinorArcs endpoint N Q, smoothCircleIntegrand N y θ) := by
  have hsub := smoothMajorArcs_subset endpoint N Q
  have hm := measurableSet_smoothMinorArcs endpoint N Q
  have hpart : smoothMajorArcs endpoint N Q ∪ smoothMinorArcs endpoint N Q = Ico 0 1 := by
    unfold smoothMinorArcs
    ext θ
    constructor
    · rintro (h | h)
      · exact hsub h
      · exact h.1
    · intro h
      by_cases hθ : θ ∈ smoothMajorArcs endpoint N Q
      · exact Or.inl hθ
      · exact Or.inr ⟨h,hθ⟩
  have hdis : Disjoint (smoothMajorArcs endpoint N Q) (smoothMinorArcs endpoint N Q) :=
    disjoint_sdiff_right
  have hi := smoothCircleIntegrableOn N y
  rw [← setIntegral_union hdis hm (hi.mono_set hsub) (hi.mono_set sdiff_subset),hpart]
  rw [smooth_triples_circle]
  change (∫ θ in (0:ℝ)..1, smoothCircleIntegrand N y θ) = _
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ico]

/-- The oscillatory phase has norm one, so Lemma 8.6 bounds exactly the
norm of the omitted part of the complex count. -/
theorem smooth_minor_integral_norm (endpoint : Bool) (N : ℕ) (y Q : ℝ) :
    ‖∫ θ in smoothMinorArcs endpoint N Q, smoothCircleIntegrand N y θ‖ ≤
      ∫ θ in smoothMinorArcs endpoint N Q, ‖smoothCircleWave N y θ‖^3 := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with θ
  have hchar (t : ℝ) : ‖smoothCircleChar t‖ = 1 := by
    simp [smoothCircleChar, Complex.norm_exp, Complex.mul_re]
  simp [smoothCircleIntegrand, norm_pow, hchar]

/-- The exact 1/10 power split in the proof of Lemma 8.6, before
invoking Proposition 5.1 or the 29/10 mean-value estimate. -/
theorem smooth_minor_moment_reduce (N : ℕ) (y Q B : ℝ) (hB : 0≤B)
    (hpoint : ∀ θ ∈ smoothMinorArcs true N Q, ‖smoothCircleWave N y θ‖ ≤ B) :
    (∫ θ in smoothMinorArcs true N Q, ‖smoothCircleWave N y θ‖^3) ≤
      B^((1:ℝ)/10) * ∫ θ in Ico (0:ℝ) 1, ‖smoothCircleWave N y θ‖^((29:ℝ)/10) := by
  let f : ℝ → ℝ := fun θ => ‖smoothCircleWave N y θ‖
  let m := smoothMinorArcs true N Q
  have hc : Continuous f := (continuous_smoothCircleWave N y).norm
  have hfc (θ : ℝ) : 0 ≤ f θ := norm_nonneg _
  have hm : MeasurableSet m := measurableSet_smoothMinorArcs true N Q
  have hsub : m ⊆ Ico (0:ℝ) 1 := sdiff_subset
  have hmoment : IntegrableOn (fun θ => f θ^((29:ℝ)/10)) (Ico (0:ℝ) 1) :=
    ((hc.rpow_const (fun _ => Or.inr (by norm_num))).continuousOn.integrableOn_Icc).mono_set
      Ico_subset_Icc_self
  change (∫ θ in m, f θ^3) ≤ _
  calc
    _ ≤ ∫ θ in m, B^((1:ℝ)/10)*f θ^((29:ℝ)/10) := by
      refine setIntegral_mono_on ?_ ((hmoment.mono_set hsub).const_mul _) hm ?_
      · exact ((hc.pow 3).continuousOn.integrableOn_Icc).mono_set (hsub.trans Ico_subset_Icc_self)
      · intro θ ht
        have hh : f θ^3 = f θ^((1:ℝ)/10)*f θ^((29:ℝ)/10) := by
          rw [← Real.rpow_add_of_nonneg (hfc θ) (by norm_num : (0:ℝ)≤1/10)
              (by norm_num : (0:ℝ)≤29/10), show (1:ℝ)/10+29/10=3 by norm_num]
          exact (Real.rpow_natCast _ 3).symm
        rw [hh]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hfc θ) (hpoint θ ht)
          (by norm_num)) (Real.rpow_nonneg (hfc θ) _)
    _ = B^((1:ℝ)/10) * ∫ θ in m, f θ^((29:ℝ)/10) := integral_const_mul _ _
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hmoment ?_ ?_) (Real.rpow_nonneg hB _)
      · exact Filter.Eventually.of_forall (fun θ => Real.rpow_nonneg (hfc θ) _)
      · exact Filter.Eventually.of_forall hsub

/-- The source prefactor x⁻¹ Ψ(x,y)^3 at x=N. -/
def smoothCircleScale (N : ℕ) (y : ℝ) : ℝ := ((friables N y).card : ℝ)^3 / N

/-- Exactly the minor-arc estimate of Lemma 8.6, conditional on the
specialized pointwise estimate (Proposition 5.1) and the 29/10 moment
(Theorem 2.3). Its saving exponent is one tenth of the pointwise one. -/
theorem smooth_minor_estimate_of_source_bounds (N : ℕ) (y Q Cpoint Cmoment c : ℝ)
    (hQ : 0<Q) (hC : 0≤Cpoint)
    (hpoint : ∀ θ ∈ smoothMinorArcs true N Q,
      ‖smoothCircleWave N y θ‖ ≤ Cpoint * (friables N y).card * Q^(-c))
    (hmoment : (∫ θ in Ico (0:ℝ) 1, ‖smoothCircleWave N y θ‖^((29:ℝ)/10)) ≤
      Cmoment * ((friables N y).card : ℝ)^((29:ℝ)/10) / N) :
    (∫ θ in smoothMinorArcs true N Q, ‖smoothCircleWave N y θ‖^3) ≤
      smoothCircleScale N y * ((Cpoint^((1:ℝ)/10) * Cmoment) * Q^(-c/10)) := by
  let P : ℝ := (friables N y).card
  have hP : 0≤P := Nat.cast_nonneg _
  have hB : 0≤Cpoint * P * Q^(-c) := by positivity
  have hr : 0≤(Cpoint * P * Q^(-c))^((1:ℝ)/10) := Real.rpow_nonneg hB _
  calc
    _ ≤ (Cpoint * P * Q^(-c))^((1:ℝ)/10) *
        (∫ θ in Ico (0:ℝ) 1, ‖smoothCircleWave N y θ‖^((29:ℝ)/10)) :=
      smooth_minor_moment_reduce N y Q _ hB hpoint
    _ ≤ (Cpoint * P * Q^(-c))^((1:ℝ)/10) *
        (Cmoment * P^((29:ℝ)/10) / N) := mul_le_mul_of_nonneg_left hmoment hr
    _ = _ := by
      have hsum : P^((1:ℝ)/10) * P^((29:ℝ)/10) = P^3 := by
        rw [← Real.rpow_add_of_nonneg hP (by norm_num : (0:ℝ)≤1/10)
            (by norm_num : (0:ℝ)≤29/10), show (1:ℝ)/10+29/10=3 by norm_num]
        exact Real.rpow_natCast P 3
      have hQpow : (Q^(-c))^((1:ℝ)/10) = Q^(-c/10) := by
        rw [← Real.rpow_mul hQ.le]
        congr 1
        ring
      rw [Real.mul_rpow (mul_nonneg hC hP) (Real.rpow_nonneg hQ.le _),Real.mul_rpow hC hP,
        hQpow, smoothCircleScale]
      change _ = P^3 / N * _
      rw [← hsum]
      ring

/-- The source deduction immediately after Lemmas 8.5 and 8.6.
The major and minor estimates remain explicit premises on the identical
completed domains. The two factors on the major arc are supplied values
of β∞ and the Euler product, not claims about their existence. -/
theorem smooth_triples_arc_error (N : ℕ) (y Q betaInf betaArith Cmajor Cminor uyInv c : ℝ)
    (hMajor :
      ‖(∫ θ in smoothMajorArcs true N Q, smoothCircleIntegrand N y θ) -
        ((smoothCircleScale N y * (betaInf * betaArith) : ℝ) : ℂ)‖ ≤
        smoothCircleScale N y * (Cmajor * uyInv))
    (hMinor :
      (∫ θ in smoothMinorArcs true N Q, ‖smoothCircleWave N y θ‖^3) ≤
        smoothCircleScale N y * (Cminor * Q^(-c))) :
    ‖((smoothTriples N y).card : ℂ) -
        ((smoothCircleScale N y * (betaInf * betaArith) : ℝ) : ℂ)‖ ≤
      smoothCircleScale N y * (Cmajor * uyInv + Cminor * Q^(-c)) := by
  rw [smooth_triples_arc_partition true N y Q,add_sub_right_comm,mul_add]
  exact (norm_add_le _ _).trans (add_le_add hMajor ((smooth_minor_integral_norm true N y Q).trans hMinor))

end
end Patience.Sharp
