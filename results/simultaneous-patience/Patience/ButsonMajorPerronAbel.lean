module
public import Patience.ButsonMinorPointRankin
public import Patience.ButsonAnalyticCircle
public import Mathlib.NumberTheory.AbelSummation

/-! # Exact Abel summation on the real-cutoff degree-one wave

Drappeau–Shao, proof of Proposition 4.5, equations (4.18)–(4.20).
The wave decomposition is a finite identity and preserves both
literal endpoint evaluations of the friable count.
-/

@[expose] public section
namespace Patience.Sharp
open Finset Real MeasureTheory Set
open scoped Interval Classical
noncomputable section

private def friableIndicator (y : ℝ) (n : ℕ) : ℂ :=
  if 0<n ∧ ∀ p : ℕ, p.Prime → p∣n → (p:ℝ)≤y then 1 else 0

private theorem friableFilter_prefix (y : ℝ) (N : ℕ) :
    (Finset.Icc 0 N).filter (fun n => 0<n ∧ ∀ p : ℕ, p.Prime → p∣n → (p:ℝ)≤y) =
      friables N y := by
  classical
  ext n
  simp only [mem_filter,Finset.mem_Icc,zero_le,true_and,mem_friables_iff]

private theorem friableIndicator_prefix (y x : ℝ) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, friableIndicator y n) = (friableCountReal x y:ℂ) := by
  classical
  unfold friableIndicator friableCountReal
  rw [← Finset.sum_filter,friableFilter_prefix]
  simp

theorem smoothCircle_hasDerivAt (δ t : ℝ) :
    HasDerivAt (fun r : ℝ => smoothCircleChar (δ*r))
      ((2*(π:ℂ)*Complex.I*(δ:ℂ))*smoothCircleChar (δ*t)) t := by
  unfold smoothCircleChar
  have H := ((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul
    (2*(π:ℂ)*Complex.I*(δ:ℂ))).cexp
  convert H using 1
  · funext r
    push_cast
    ring_nf
    rfl
  · push_cast
    simp only [Complex.ofRealCLM_apply,Complex.ofReal_one]
    ring

/-- Exact Abel summation on a literal wave difference, valid for
non-integral endpoints as well as integer endpoints. -/
theorem smoothCircleWave_sub_abel {r x y δ : ℝ} (hr : 0≤r) (hrx : r≤x) :
    smoothCircleWave ⌊x⌋₊ y δ-smoothCircleWave ⌊r⌋₊ y δ =
      smoothCircleChar (δ*x)*(friableCountReal x y:ℂ) -
      smoothCircleChar (δ*r)*(friableCountReal r y:ℂ) -
      ∫ t in r..x, ((2*(π:ℂ)*Complex.I*(δ:ℂ))*smoothCircleChar (δ*t))*
        (friableCountReal t y:ℂ) := by
  classical
  let f (t : ℝ) := smoothCircleChar (δ*t)
  let c := friableIndicator y
  have hder : (deriv f) = fun t => (2*(π:ℂ)*Complex.I*(δ:ℂ))*smoothCircleChar (δ*t) :=
    funext fun t => (smoothCircle_hasDerivAt δ t).deriv
  have hc : Continuous (deriv f) := by rw [hder]; unfold smoothCircleChar; fun_prop
  have habel := sum_mul_eq_sub_sub_integral_mul (f:=f) c hr hrx
    (fun t _ => (smoothCircle_hasDerivAt δ t).differentiableAt)
    hc.continuousOn.integrableOn_Icc
  simp_rw [show c=friableIndicator y from rfl,friableIndicator_prefix,hder] at habel
  rw [← intervalIntegral.integral_of_le hrx] at habel
  have hpref (z : ℝ) :
      (∑ n ∈ Finset.Icc 0 ⌊z⌋₊, f n*c n) = smoothCircleWave ⌊z⌋₊ y δ := by
    unfold f c friableIndicator smoothCircleWave
    simp_rw [mul_ite,mul_one,mul_zero,← Finset.sum_filter]
    rw [friableFilter_prefix]
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_comm]
  have hU : Disjoint (Finset.Icc 0 ⌊r⌋₊) (Finset.Ioc ⌊r⌋₊ ⌊x⌋₊) := by
    rw [Finset.disjoint_left]
    intro n hn hm
    exact (not_lt_of_ge (Finset.mem_Icc.mp hn).2) (Finset.mem_Ioc.mp hm).1
  have hEq : (Finset.Icc 0 ⌊r⌋₊) ∪ (Finset.Ioc ⌊r⌋₊ ⌊x⌋₊) =
      Finset.Icc 0 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_Ioc,zero_le,true_and]
    have h := Nat.floor_le_floor hrx
    omega
  have H := Finset.sum_union (f:=fun n : ℕ => f n*c n) hU
  rw [hEq,hpref x,hpref r] at H
  rw [H,add_sub_cancel_left]
  exact habel

end
end Patience.Sharp
