module
public import Patience.ButsonMajorCharacterWave
public import Patience.ButsonMajorPerronAbel
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! # Signed phase transfer for the source friable character sums

Drappeau–Shao, proof of Proposition 4.3, final Abel summation step.
Real endpoints, including the lower cutoff, retain their literal floor.
-/

@[expose] public section
namespace Patience.Sharp
open Finset Real MeasureTheory Set
open scoped Interval Classical
noncomputable section

private def smoothPhasePrefix (c : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, c n

private def smoothPhaseTwist (c : ℕ → ℂ) (δ x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, smoothCircleChar (δ*n)*c n

private def smoothPhaseDeriv (δ t : ℝ) : ℂ :=
  (2*(π:ℂ)*Complex.I*(δ:ℂ))*smoothCircleChar (δ*t)

private theorem smoothPhaseTwist_from_cutoff (c : ℕ → ℂ) (δ : ℝ) {r x : ℝ}
    (hr : 0≤r) (hrx : r≤x) :
    smoothPhaseTwist c δ x = smoothPhaseTwist c δ r +
      (smoothCircleChar (δ*x)*smoothPhasePrefix c x -
      smoothCircleChar (δ*r)*smoothPhasePrefix c r) -
      ∫ t in r..x, smoothPhaseDeriv δ t * smoothPhasePrefix c t := by
  let f (t : ℝ) := smoothCircleChar (δ*t)
  have hder : deriv f = smoothPhaseDeriv δ :=
    funext fun t => (smoothCircle_hasDerivAt δ t).deriv
  have hc : Continuous (deriv f) := by
    rw [hder]
    unfold smoothPhaseDeriv smoothCircleChar
    fun_prop
  have hab := sum_mul_eq_sub_sub_integral_mul (f:=f) c hr hrx
    (fun t _ => (smoothCircle_hasDerivAt δ t).differentiableAt)
    hc.continuousOn.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hrx,hder] at hab
  change ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, f n*c n =
    (∑ n ∈ Finset.Icc 0 ⌊r⌋₊, f n*c n) +
      (f x * (∑ n ∈ Finset.Icc 0 ⌊x⌋₊,c n) -
        f r * (∑ n ∈ Finset.Icc 0 ⌊r⌋₊,c n)) -
      ∫ t in r..x, smoothPhaseDeriv δ t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊,c n
  have hsplit :
      (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, f n*c n) =
        (∑ n ∈ Finset.Icc 0 ⌊r⌋₊, f n*c n) + ∑ n ∈ Finset.Ioc ⌊r⌋₊ ⌊x⌋₊, f n*c n :=
    by
      have hD : Disjoint (Finset.Icc 0 ⌊r⌋₊) (Finset.Ioc ⌊r⌋₊ ⌊x⌋₊) := by
        rw [Finset.disjoint_left]
        intro n hn hm
        exact (not_lt_of_ge (Finset.mem_Icc.mp hn).2) (Finset.mem_Ioc.mp hm).1
      have hU : (Finset.Icc 0 ⌊r⌋₊) ∪ (Finset.Ioc ⌊r⌋₊ ⌊x⌋₊) =
          Finset.Icc 0 ⌊x⌋₊ := by
        ext n
        simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_Ioc,zero_le,true_and]
        have h := Nat.floor_le_floor hrx
        omega
      simpa only [hU] using (Finset.sum_union (f:=fun n : ℕ => f n*c n) hD)
  rw [hsplit,hab]
  ring

private def smoothFriableCoeff (y : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m) (n : ℕ) : ℂ :=
  if 0<n ∧ ∀ p : ℕ, p.Prime → p∣n → (p:ℝ)≤y then χ (n:ZMod m) else 0

private theorem smoothFriableCoeff_twist (x y δ : ℝ) {m : ℕ}
    (χ : DirichletCharacter ℂ m) :
    smoothPhaseTwist (smoothFriableCoeff y χ) δ x = smoothMajorTwistedFriable x y δ m χ := by
  unfold smoothPhaseTwist smoothFriableCoeff smoothMajorTwistedFriable
  simp_rw [mul_ite,mul_zero,← Finset.sum_filter]
  have h : (Finset.Icc 0 ⌊x⌋₊).filter
      (fun n => 0<n ∧ ∀ p : ℕ, p.Prime → p∣n → (p:ℝ)≤y)=friables ⌊x⌋₊ y := by
    ext n
    simp only [mem_filter,Finset.mem_Icc,zero_le,true_and,mem_friables_iff]
  rw [h]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_comm δ,mul_comm]

private theorem smoothFriableCoeff_prefix (x y : ℝ) {m : ℕ}
    (χ : DirichletCharacter ℂ m) :
    smoothPhasePrefix (smoothFriableCoeff y χ) x = smoothMajorTwistedFriable x y 0 m χ := by
  rw [← smoothFriableCoeff_twist]
  simp [smoothPhaseTwist,smoothPhasePrefix,smoothCircleChar]

/-- Actual friable character sum at a signed phase: both cutoff endpoints
are explicit. The argument applies directly at x/d and phase dδ. -/
theorem smoothMajorTwistedFriable_cutoff_abel {r x y δ : ℝ} {m : ℕ}
    (χ : DirichletCharacter ℂ m) (hr : 0≤r) (hrx : r≤x) :
    smoothMajorTwistedFriable x y δ m χ =
      smoothMajorTwistedFriable r y δ m χ +
      (smoothCircleChar (δ*x)*smoothMajorTwistedFriable x y 0 m χ -
        smoothCircleChar (δ*r)*smoothMajorTwistedFriable r y 0 m χ) -
      ∫ t in r..x, ((2*(π:ℂ)*Complex.I*(δ:ℂ))*smoothCircleChar (δ*t)) *
        smoothMajorTwistedFriable t y 0 m χ := by
  simpa only [smoothFriableCoeff_twist,smoothFriableCoeff_prefix,smoothPhaseDeriv]
    using smoothPhaseTwist_from_cutoff (smoothFriableCoeff y χ) δ hr hrx

/-- Quantitative signed transfer from the uniform true rational character
bound on [r,x]. The low prefix is retained, not assumed small. -/
theorem smoothMajorTwistedFriable_signed_bound {r x y δ B : ℝ} {m : ℕ}
    (χ : DirichletCharacter ℂ m) (hr : 0≤r) (hrx : r≤x)
    (hB : ∀ t ∈ Icc r x, ‖smoothMajorTwistedFriable t y 0 m χ‖≤B) :
    ‖smoothMajorTwistedFriable x y δ m χ‖ ≤
      ‖smoothMajorTwistedFriable r y δ m χ‖+(2+2*π*|δ| * (x-r))*B := by
  let w (t : ℝ) := smoothCircleChar (δ*t)
  let w' (t : ℝ) := smoothPhaseDeriv δ t
  let P (t : ℝ) := smoothMajorTwistedFriable t y 0 m χ
  have hN (t : ℝ) : ‖w t‖=1 := by simp [w,smoothCircleChar,Complex.norm_exp,Complex.mul_re]
  have hN' (t : ℝ) : ‖w' t‖=2*π*|δ| := by
    change ‖(2*(π:ℂ)*Complex.I*(δ:ℂ))*w t‖=_
    simp only [norm_mul,hN,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos pi_pos,show ‖(2:ℂ)‖=2 by norm_num]
  have hEdge (t : ℝ) (ht : t∈Icc r x) : ‖w t*P t‖≤B := by
    rw [norm_mul,hN,one_mul]
    exact hB t ht
  have hIntegral : ‖∫ t in r..x,w' t*P t‖≤(2*π*|δ| * B)*(x-r) := by
    have hh (t : ℝ) (ht : t∈uIoc r x) : ‖w' t*P t‖≤2*π*|δ| * B := by
      rw [norm_mul,hN']
      rw [uIoc_of_le hrx] at ht
      exact mul_le_mul_of_nonneg_left (hB t (Ioc_subset_Icc_self ht)) (by positivity)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hrx)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [smoothMajorTwistedFriable_cutoff_abel χ hr hrx]
  change ‖smoothMajorTwistedFriable r y δ m χ +
    (w x*P x-w r*P r) - ∫ t in r..x,w' t*P t‖ ≤ _
  calc
    _ ≤ ‖smoothMajorTwistedFriable r y δ m χ+(w x*P x-w r*P r)‖+
        ‖∫ t in r..x,w' t*P t‖ := norm_sub_le _ _
    _ ≤ (‖smoothMajorTwistedFriable r y δ m χ‖+(B+B))+
        (2*π*|δ| * B)*(x-r) := add_le_add
        ((norm_add_le _ _).trans (add_le_add_right
          ((norm_sub_le _ _).trans (add_le_add (hEdge x ⟨hrx,le_rfl⟩) (hEdge r ⟨le_rfl,hrx⟩))) _))
        hIntegral
    _ = _ := by ring

/-- The part omitted below the Abel cutoff is bounded by the actual
friable count at that cutoff, without a character-sum hypothesis. -/
theorem smoothMajorTwistedFriable_norm_le_count {r y δ : ℝ} {m : ℕ}
    (χ : DirichletCharacter ℂ m) :
    ‖smoothMajorTwistedFriable r y δ m χ‖ ≤ (friables ⌊r⌋₊ y).card := by
  unfold smoothMajorTwistedFriable
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ friables ⌊r⌋₊ y, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      rw [norm_mul, show ‖smoothCircleChar ((n:ℝ)*δ)‖=1 by
        simp [smoothCircleChar,Complex.norm_exp,Complex.mul_re],mul_one]
      exact χ.norm_le_one _
    _ = _ := by simp

end
end Patience.Sharp
