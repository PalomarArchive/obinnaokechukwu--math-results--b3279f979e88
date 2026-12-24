module
public import Patience.ButsonAnalyticMajorGeometry
public import Patience.ButsonAnalyticSaddle
public import Patience.ButsonMinorMomentDensity

/-! # Exact degree-one minor-arc source ranges

Published Drappeau–Shao §5.4 distinguishes the broad denominator
range from the range covered by the stated reduced approximant.
The latter satisfies Harper's degree-one Theorem 1 size hypotheses
in the fixed-polylogarithmic application. On the broad range,
the checked density lower bound converts an absolute saving to
a Ψ-relative saving. Neither source wave estimate is assumed true
by virtue of these scalar/geometry deductions. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter Set
open scoped Topology
noncomputable section

/-- Source approximation height for θ=a/q+δ, degree one. -/
def minorApproxHeight (X a q : ℕ) (θ : ℝ) : ℝ :=
  (q:ℝ)*(1+|θ-(a:ℝ)/q| * (X:ℝ))

/-- Membership in the completed minor arcs excludes every reduced
approximation of height at most Q, including the 1/1 endpoint. -/
theorem minorApproxHeight_gt_of_minor {X a q : ℕ} {Q θ : ℝ}
    (hX : 0<X) (hq : 0<q) (ha : a≤q) (hc : a.Coprime q)
    (hθ : θ∈smoothMinorArcs true X Q) :
    Q < minorApproxHeight X a q θ := by
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hX0 : (0:ℝ)<X := by exact_mod_cast hX
  have habs : (q:ℝ)*|θ-(a:ℝ)/q| = |(q:ℝ)*θ-a| := by
    rw [← abs_of_nonneg hq0.le,← abs_mul,abs_of_nonneg hq0.le]
    congr 1
    field_simp [hq0.ne']
  by_contra! hh
  have hheight : minorApproxHeight X a q θ = (q:ℝ) + |(q:ℝ)*θ-a| * (X:ℝ) := by
    rw [minorApproxHeight,mul_add,mul_one,← mul_assoc,habs]
  have hqQ : (q:ℝ)≤Q := by
    rw [hheight] at hh
    linarith only [hh,mul_nonneg (abs_nonneg ((q:ℝ)*θ-a)) hX0.le]
  have hr : |(q:ℝ)*θ-a|≤Q/(X:ℝ) :=
    (le_div_iff₀ hX0).2 (by rw [hheight] at hh; linarith)
  apply hθ.2
  classical
  simp only [smoothMajorArcs,mem_iUnion]
  refine ⟨q,a,?_⟩
  have hcond : 0<q ∧ (q:ℝ)≤Q ∧ (a<q ∨ (true=true ∧ a=q)) ∧ a.Coprime q :=
    ⟨hq,hqQ,(lt_or_eq_of_le ha).imp id (fun he => ⟨rfl,he⟩),hc⟩
  rw [ite_eq_left (show 0<q ∧ (q:ℝ)≤Q ∧ (a<q ∨ (True ∧ a=q)) ∧ a.Coprime q from by simpa using hcond)]
  exact ⟨hθ.1,hr⟩

/-- A θ on a broad completed major arc but a narrow completed minor
arc has a genuine reduced approximant with Q<height≤2R. -/
theorem minorApproxHeight_window {X : ℕ} {Q R θ : ℝ}
    (hX : 0<X) (hs : θ∈smoothMinorArcs true X Q) (hb : θ∈smoothMajorArcs true X R) :
    ∃ q a : ℕ, 0<q ∧ a≤q ∧ a.Coprime q ∧
      Q<minorApproxHeight X a q θ ∧ minorApproxHeight X a q θ≤2*R := by
  classical
  simp only [smoothMajorArcs,mem_iUnion] at hb
  obtain ⟨q,a,h⟩ := hb
  split at h
  next hg =>
    obtain ⟨hq,hqR,ha,hac⟩ := hg
    have haa : a≤q := ha.elim Nat.le_of_lt (fun ht => ht.2.le)
    exact ⟨q,a,hq,haa,hac,minorApproxHeight_gt_of_minor hX hq haa hac hs,
      smoothSourceArc_height hX hq hqR h⟩
  next => exact False.elim h

/-- The actual y=(log X)^κ satisfies the Harper size condition for
any height up to 2 X^(1/10). No wave bound is used to prove this. -/
theorem minorHarperHeight_size_eventually {κ : ℕ} (hκ : 3≤κ) :
    ∀ᶠ X : ℕ in atTop,
      let y := saddleCutoff κ X
      (log (X:ℝ))^3≤y ∧ y≤(X:ℝ)^((1:ℝ)/3) ∧
        ∀ H : ℝ, 0≤H → H≤2*(X:ℝ)^((1:ℝ)/10) → H^2*y^3≤(X:ℝ)/4 := by
  have ht : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := tendsto_log_atTop.comp ht
  have hy := (isLittleO_log_rpow_rpow_atTop (κ:ℝ) (by norm_num : (0:ℝ)<1/3)).bound
    (c:=1) (by norm_num)
  have hb := (isLittleO_log_rpow_rpow_atTop ((3*κ:ℕ):ℝ) (by norm_num : (0:ℝ)<4/5)).bound
    (c:=1/16) (by norm_num)
  filter_upwards [hL.eventually_ge_atTop 1,ht.eventually hy,ht.eventually hb,
    eventually_gt_atTop (0:ℕ)] with X hX hy' hb' hX0
  let y := saddleCutoff κ X
  have hy0 : 0≤y := pow_nonneg (zero_le_one.trans hX) _
  have hx0 : (0:ℝ)<X := by exact_mod_cast hX0
  have hby : y^3≤(X:ℝ)^((4:ℝ)/5)/16 := by
    change ‖(log (X:ℝ))^((3*κ:ℕ):ℝ)‖≤(1/16)*‖(X:ℝ)^((4:ℝ)/5)‖ at hb'
    rw [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hx0.le _)] at hb'
    unfold y saddleCutoff
    rw [← pow_mul,mul_comm κ 3]
    simpa only [div_eq_mul_inv,one_div,one_mul,mul_comm] using hb'
  change (log (X:ℝ))^3≤y ∧ y≤(X:ℝ)^((1:ℝ)/3) ∧ _
  refine ⟨pow_le_pow_right₀ hX hκ,?_,?_⟩
  · change ‖(log (X:ℝ))^(κ:ℝ)‖≤1*‖(X:ℝ)^((1:ℝ)/3)‖ at hy'
    rw [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hx0.le _),one_mul] at hy'
    exact hy'
  · intro H hH₀ hH
    have hR : H^2≤4*(X:ℝ)^((1:ℝ)/5) := by
      refine (pow_le_pow_left₀ hH₀ hH 2).trans_eq ?_
      rw [mul_pow,← rpow_natCast ((X:ℝ)^((1:ℝ)/10)),← rpow_mul hx0.le]
      norm_num
    calc
      _ ≤ (4*(X:ℝ)^((1:ℝ)/5))*((X:ℝ)^((4:ℝ)/5)/16) :=
        mul_le_mul hR hby (by positivity) (by positivity)
      _ = _ := by
        have hh : (X:ℝ)^((1:ℝ)/5)*(X:ℝ)^((4:ℝ)/5)=X := by
          rw [← rpow_add hx0,show (1:ℝ)/5+4/5=1 by norm_num,rpow_one]
        nlinarith only [hh]

/-- Outside the broad source arcs, an absolute X^(1−σ) bound,
when supplied by the cited estimate, gives the stated relative
minor saving from the proved near-linear smooth density. -/
theorem minorBroad_relative_of_absolute {κ X : ℕ} {σ Q y B : ℝ}
    (hX : 1≤X) (hσ : 0<σ) (hκσ : 4/(κ:ℝ)≤σ/2)
    (hQ : 0<Q) (hQX : Q≤(X:ℝ)) (hB : 0≤B)
    (hcount : (X:ℝ)^(1-4/(κ:ℝ))≤(friables X y).card)
    {θ : ℝ} (habs : ‖smoothCircleWave X y θ‖≤B*(X:ℝ)^(1-σ)) :
    ‖smoothCircleWave X y θ‖≤B*((friables X y).card:ℝ)*Q^(-σ/2) := by
  have hX1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hX0 := zero_lt_one.trans_le hX1
  have h₁ := rpow_le_rpow_of_exponent_le hX1 (show 1-σ≤(1-4/(κ:ℝ))+(-σ/2) by linarith)
  have h₂ := rpow_le_rpow_of_nonpos hQ hQX (show -σ/2≤0 by linarith)
  rw [rpow_add hX0] at h₁
  exact habs.trans ((mul_le_mul_of_nonneg_left (h₁.trans
    (mul_le_mul hcount h₂ (rpow_nonneg hX0.le _) (Nat.cast_nonneg _))) hB).trans_eq (by ring))

/-- At the actual polylog cutoff the density hypothesis is discharged
using the existing proved smooth counting lower bound, so only the
absolute source wave estimate remains as an input to the broad branch. -/
theorem minorBroad_relative_polylog_eventually {κ : ℕ} (hκ : 4≤κ) {σ : ℝ}
    (hσ : 0<σ) (hκσ : 4/(κ:ℝ)≤σ/2) :
    ∀ᶠ X : ℕ in atTop,
      ∀ Q B θ : ℝ, 0<Q → Q≤(X:ℝ) → 0≤B →
        ‖smoothCircleWave X (saddleCutoff κ X) θ‖≤B*(X:ℝ)^(1-σ) →
        ‖smoothCircleWave X (saddleCutoff κ X) θ‖≤
          B*((friables X (saddleCutoff κ X)).card:ℝ)*Q^(-σ/2) := by
  filter_upwards [friables_polylog_power_lower hκ,eventually_ge_atTop (1:ℕ)] with X hcount hX
  intro Q B θ hQ hQX hB h
  exact minorBroad_relative_of_absolute hX hσ hκσ hQ hQX hB hcount h

end
end Patience.Sharp
