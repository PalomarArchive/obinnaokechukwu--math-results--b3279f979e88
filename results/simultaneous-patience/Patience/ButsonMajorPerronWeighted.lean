module
public import Patience.ButsonMajorPerronAbel
public import Patience.ButsonMajorPerronContour
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The actual weighted Mellin integral on a finite cutoff interval

The exact integration-by-parts step in Drappeau–Shao, Proposition
4.5, p. 268. Both real endpoint terms of the contour are retained.
-/

@[expose] public section
namespace Patience.Sharp
open Real Set MeasureTheory
open scoped Interval
noncomputable section

private def weightedLine (a : ℝ) (v : ℝ) := smoothPerronLine a v

private theorem weightedLine_re (a v : ℝ) : (weightedLine a v).re=a := by
  simp [weightedLine,smoothPerronLine,Complex.add_re,Complex.mul_re]

private theorem weightedLine_ne {a : ℝ} (ha : 0<a) (v : ℝ) : weightedLine a v≠0 := by
  intro h
  have hh := congrArg Complex.re h
  rw [weightedLine_re,Complex.zero_re] at hh
  exact ha.ne' hh

private theorem weightedEuler_continuous {a : ℝ} (ha : 0<a) (y : ℝ) :
    Continuous (fun v => smoothPerronEuler y (weightedLine a v)) := by
  unfold smoothPerronEuler
  apply continuous_finsetProd
  intro p hp
  have h : Continuous (fun v => 1-smoothPerronGeo p (weightedLine a v)) := by
    unfold weightedLine smoothPerronLine smoothPerronGeo
    fun_prop
  apply h.inv₀
  intro v he
  have H := smoothPerronGeo_norm_lt_one (mem_saddlePrimes.mp hp).1
    (z:=weightedLine a v) (by rwa [weightedLine_re])
  rw [← sub_eq_zero.mp he,norm_one] at H
  exact (lt_irrefl _) H

def weightedPower (t : ℝ) (z : ℂ) := Complex.exp (z*(log t:ℂ))

private theorem weightedPower_primitive {t : ℝ} (ht : 0<t) {z : ℂ} (hz : z≠0) :
    HasDerivAt (fun r : ℝ => weightedPower r z/z) (weightedPower t (z-1)) t := by
  have h1 : HasDerivAt (fun r : ℝ => (log r:ℂ)) (t⁻¹:ℝ) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_log ht.ne')
    simpa [Function.comp_def,Complex.ofRealCLM_apply,one_mul] using h
  have h2 := ((h1.const_mul z).cexp).div_const z
  convert h2 using 1
  · rfl
  unfold weightedPower
  have he : (z-1)*(log t:ℂ)=z*(log t:ℂ)-(log t:ℂ) := by ring
  rw [he,Complex.exp_sub,← Complex.ofReal_exp,exp_log ht]
  push_cast
  field_simp

/-- Continuous weights times the actual signed contour are integrable
on every compact positive interval, by the actual product measure. -/
theorem smoothPerronContour_intervalIntegrable_mul {r x y a H : ℝ} {w : ℝ → ℂ}
    (hr : 0<r) (hrx : r≤x) (ha : 0<a) (hw : Continuous w) :
    IntervalIntegrable (fun t => w t*smoothPerronContour t y a H) volume r x := by
  let z := weightedLine a
  let S := Icc r x
  let T := Icc (-H) H
  let p (t v : ℝ) := weightedPower t (z v)*smoothPerronEuler y (z v)/(z v)
  have hz : Continuous z := by unfold z weightedLine smoothPerronLine; fun_prop
  have hp : ContinuousOn (fun q : ℝ×ℝ => p q.1 q.2) (S ×ˢ T) := by
    have hlog : ContinuousOn (fun q : ℝ×ℝ => log q.1) (S ×ˢ T) :=
      continuous_fst.continuousOn.log (fun _ h => (hr.trans_le h.1.1).ne')
    have h1 : ContinuousOn (fun q : ℝ×ℝ => z q.2) (S ×ˢ T) :=
      (hz.comp continuous_snd).continuousOn
    exact ((((h1.mul (Complex.continuous_ofReal.comp_continuousOn hlog)).cexp).mul
      (((weightedEuler_continuous ha y).comp continuous_snd).continuousOn)).div
      h1 (fun q _ => weightedLine_ne ha q.2))
  let F (t v : ℝ) := (w t*(2*(π:ℂ))⁻¹)*p t v
  have hF : ContinuousOn (Function.uncurry F) (S ×ˢ T) :=
    ((hw.comp continuous_fst).mul_const _).continuousOn.mul hp
  have hFi : Integrable (Function.uncurry F) ((volume.restrict S).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]
    exact hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hrx]
  have heq : (fun t => w t*smoothPerronContour t y a H) =
      (fun t => ∫ v in T, F t v) := by
    funext t
    unfold F p T smoothPerronContour z weightedLine weightedPower
    rw [integral_const_mul]
    ring
  rw [heq]
  exact hFi.integral_prod_left

/-- The actual Mellin integrand on the retained wave interval.
An independent lower cutoff can be sent towards zero later. -/
def smoothPerronWeightedContour (r x y a H δ : ℝ) : ℂ :=
  (2*(π:ℂ))⁻¹ * ∫ v in -H..H, smoothPerronEuler y (smoothPerronLine a v)*
    (∫ t in r..x, smoothCircleChar (δ*t)*weightedPower t (smoothPerronLine a v-1))

/-- Exact continuous version of the cut-off Abel operation on the
true Perron contour, proved by interval integration by parts and
Fubini on the actual compact rectangle. -/
theorem smoothPerronWeightedContour_eq_abel {r x y a H δ : ℝ}
    (hr : 0<r) (hrx : r≤x) (ha : 0<a) (hH : 0≤H) :
    smoothPerronWeightedContour r x y a H δ =
      smoothCircleChar (δ*x)*smoothPerronContour x y a H -
      smoothCircleChar (δ*r)*smoothPerronContour r y a H -
      ∫ t in r..x, ((2*(π:ℂ)*Complex.I*(δ:ℂ))*smoothCircleChar (δ*t))*
        smoothPerronContour t y a H := by
  let S := Icc r x
  let T := Icc (-H) H
  let z := weightedLine a
  let w (t : ℝ) := smoothCircleChar (δ*t)
  let w' (t : ℝ) := (2*(π:ℂ)*Complex.I*(δ:ℂ))*w t
  let e (v : ℝ) := smoothPerronEuler y (z v)
  let p (t v : ℝ) := weightedPower t (z v)/(z v)
  let d := (2*(π:ℂ))⁻¹
  have hH₂ : -H≤H := by linarith
  have hScompact : IsCompact S := isCompact_Icc
  have hTcompact : IsCompact T := isCompact_Icc
  have hz : Continuous z := by unfold z weightedLine smoothPerronLine; fun_prop
  have he : Continuous e := weightedEuler_continuous ha y
  have hw : Continuous w := by unfold w smoothCircleChar; fun_prop
  have hw' : Continuous w' := continuous_const.mul hw
  have hp : ContinuousOn (fun q : ℝ×ℝ => p q.1 q.2) (S ×ˢ T) := by
    have hlog : ContinuousOn (fun q : ℝ×ℝ => log q.1) (S ×ˢ T) :=
      (continuous_fst.continuousOn.log fun q hq =>
        (hr.trans_le ((Set.mem_prod.mp hq).1.1)).ne')
    have h1 : ContinuousOn (fun q : ℝ×ℝ => z q.2) (S ×ˢ T) :=
      (hz.comp continuous_snd).continuousOn
    exact ((h1.mul (Complex.continuous_ofReal.comp_continuousOn hlog)).cexp).div
      h1 (fun q _ => weightedLine_ne ha q.2)
  let F (t v : ℝ) := (w' t)*(e v*p t v)
  have hF : ContinuousOn (Function.uncurry F) (S ×ˢ T) :=
    (hw'.comp continuous_fst).continuousOn.mul ((he.comp continuous_snd).continuousOn.mul hp)
  have hFi : Integrable (Function.uncurry F) ((volume.restrict S).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]
    exact hF.integrableOn_compact (hScompact.prod hTcompact)
  have hswap : (∫ t in r..x, ∫ v in -H..H,F t v) =
      ∫ v in -H..H, ∫ t in r..x,F t v := by
    simp only [intervalIntegral.integral_of_le hrx,intervalIntegral.integral_of_le hH₂,
      ← integral_Icc_eq_integral_Ioc]
    exact integral_integral_swap hFi
  have hp_cont (v : ℝ) : ContinuousOn (fun t => p t v) S := by
    have hl : ContinuousOn (fun t => log t) S :=
      continuous_id.continuousOn.log (fun _ ht => (hr.trans_le ht.1).ne')
    exact ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hl)).cexp).div_const _
  have hpow_cont (v : ℝ) : ContinuousOn (fun t => weightedPower t (z v-1)) S := by
    have hl : ContinuousOn (fun t => log t) S :=
      continuous_id.continuousOn.log (fun _ ht => (hr.trans_le ht.1).ne')
    exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hl)).cexp
  have hIBP (v : ℝ) : (∫ t in r..x, w t*weightedPower t (z v-1)) =
      w x*p x v-w r*p r v-∫ t in r..x, w' t*p t v := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u:=w) (v:=fun t => p t v) (u':=w') (v':=fun t => weightedPower t (z v-1))
    · exact hw.continuousOn
    · rw [uIcc_of_le hrx]
      exact hp_cont v
    · exact fun t _ => smoothCircle_hasDerivAt δ t
    · intro t ht
      rw [min_eq_left hrx,max_eq_right hrx] at ht
      exact weightedPower_primitive (hr.trans ht.1) (weightedLine_ne ha v)
    · exact hw'.intervalIntegrable r x
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hrx]
      exact (hpow_cont v).integrableOn_Icc
  have hC (t : ℝ) : smoothPerronContour t y a H = d*∫ v in -H..H, e v*p t v := by
    unfold smoothPerronContour
    rw [intervalIntegral.integral_of_le hH₂,← integral_Icc_eq_integral_Ioc]
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro v
    unfold e p z weightedPower weightedLine
    ring
  have hv_cont (t : ℝ) : Continuous (fun v => e v*p t v) := by
    apply he.mul
    unfold p weightedPower
    exact ((hz.mul_const _).cexp).div hz (weightedLine_ne ha)
  have hI (t : ℝ) : IntervalIntegrable (fun v => w t*(e v*p t v)) volume (-H) H :=
    (continuous_const.mul (hv_cont t)).intervalIntegrable _ _
  have hFI : IntervalIntegrable (fun v => ∫ t in r..x, F t v) volume (-H) H := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hH₂]
    simp only [intervalIntegral.integral_of_le hrx,← integral_Icc_eq_integral_Ioc]
    exact hFi.swap.integral_prod_left
  have hsplit (v : ℝ) : e v*(∫ t in r..x, w t*weightedPower t (z v-1)) =
      w x*(e v*p x v)-w r*(e v*p r v)-∫ t in r..x, F t v := by
    rw [hIBP,mul_sub,mul_sub,← intervalIntegral.integral_const_mul]
    ring_nf
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    unfold F
    ring
  unfold smoothPerronWeightedContour
  change d*(∫ v in -H..H, e v*(∫ t in r..x, w t*weightedPower t (z v-1))) = _
  rw [show (fun v => e v*(∫ t in r..x, w t*weightedPower t (z v-1))) =
    (fun v => w x*(e v*p x v)-w r*(e v*p r v)-∫ t in r..x, F t v) from funext hsplit]
  rw [intervalIntegral.integral_sub ((hI x).sub (hI r)) hFI,
    intervalIntegral.integral_sub (hI x) (hI r),← hswap,hC x,hC r]
  simp_rw [hC,intervalIntegral.integral_const_mul]
  have heq : (fun t => w' t*(d*(∫ v in -H..H,e v*p t v))) =
      fun t => d*(∫ v in -H..H,F t v) := by
    funext t
    unfold F
    rw [intervalIntegral.integral_const_mul]
    ring
  change _ = w x*(d*(∫ v in -H..H,e v*p x v))-w r*(d*(∫ v in -H..H,e v*p r v))-
    ∫ t in r..x,w' t*(d*(∫ v in -H..H,e v*p t v))
  rw [heq,intervalIntegral.integral_const_mul]
  ring

end
end Patience.Sharp
