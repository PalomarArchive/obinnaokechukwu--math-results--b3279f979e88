module
public import Patience.ButsonMinorPointRankin
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The actual finite smooth Euler product and its saddle derivative

Drappeau–Shao §4.3, Proposition 4.5 (and §2, equation (2.1)).
The analytic kernel in the Perron integral is differentiated at its
genuine positive saddle, without assuming any estimate for Ψ. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

def smoothPerronGeo (p : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-z*(log (p:ℝ) : ℂ))

/-- The finite Euler product ζ(s,y) in the published Perron integral. -/
def smoothPerronEuler (y : ℝ) (z : ℂ) : ℂ :=
  ∏ p ∈ saddlePrimes y, (1-smoothPerronGeo p z)⁻¹

/-- Exact logarithmic derivative, written without a branch of log. -/
def smoothPerronLogSlope (y : ℝ) (z : ℂ) : ℂ :=
  ∑ p ∈ saddlePrimes y, -(log (p:ℝ) : ℂ) * smoothPerronGeo p z / (1-smoothPerronGeo p z)

theorem smoothPerronGeo_norm {p : ℕ} (hp : p.Prime) (z : ℂ) :
    ‖smoothPerronGeo p z‖ = (p:ℝ)^(-z.re) := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  rw [smoothPerronGeo,Complex.norm_exp,rpow_def_of_pos hp0]
  congr 1
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  ring

theorem smoothPerronGeo_norm_lt_one {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0<z.re) :
    ‖smoothPerronGeo p z‖ < 1 := by
  rw [smoothPerronGeo_norm hp]
  exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hz)

private theorem smoothPerron_denom_ne {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0<z.re) :
    1-smoothPerronGeo p z≠0 := by
  intro he
  have hh := smoothPerronGeo_norm_lt_one hp hz
  rw [← (sub_eq_zero.mp he),norm_one] at hh
  exact (lt_irrefl _) hh

theorem smoothPerronEuler_ne_zero (y : ℝ) {z : ℂ} (hz : 0<z.re) :
    smoothPerronEuler y z ≠ 0 := by
  unfold smoothPerronEuler
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact inv_ne_zero (smoothPerron_denom_ne (mem_saddlePrimes.mp hp).1 hz)

private theorem smoothPerronGeo_hasDerivAt (p : ℕ) (z : ℂ) :
    HasDerivAt (smoothPerronGeo p) (-(log (p:ℝ):ℂ)*smoothPerronGeo p z) z := by
  have h : HasDerivAt (fun w : ℂ => -w*(log (p:ℝ):ℂ)) (-(log (p:ℝ):ℂ)) z := by
    simpa using ((hasDerivAt_id z).neg.mul_const (log (p:ℝ):ℂ))
  rw [mul_comm (-(log (p:ℝ):ℂ))]
  exact h.cexp

private theorem smoothPerron_factor_hasDerivAt {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0<z.re) :
    HasDerivAt (fun w => (1-smoothPerronGeo p w)⁻¹)
      ((1-smoothPerronGeo p z)⁻¹ *
        (-(log (p:ℝ):ℂ)*smoothPerronGeo p z/(1-smoothPerronGeo p z))) z := by
  have hd := smoothPerron_denom_ne hp hz
  have h : HasDerivAt (fun w => 1-smoothPerronGeo p w)
      ((log (p:ℝ):ℂ)*smoothPerronGeo p z) z := by
    have he : ((0:ℂ)-(-(log (p:ℝ):ℂ)*smoothPerronGeo p z)) =
        (log (p:ℝ):ℂ)*smoothPerronGeo p z := by ring
    rw [← he]
    exact (hasDerivAt_const z (1:ℂ)).sub (smoothPerronGeo_hasDerivAt p z)
  have hi := h.inv hd
  change HasDerivAt (fun w => (1-smoothPerronGeo p w)⁻¹)
    (-((log (p:ℝ):ℂ)*smoothPerronGeo p z)/(1-smoothPerronGeo p z)^2) z at hi
  convert hi using 1
  field_simp

theorem smoothPerronEuler_hasDerivAt (y : ℝ) {z : ℂ} (hz : 0<z.re) :
    HasDerivAt (smoothPerronEuler y) (smoothPerronEuler y z*smoothPerronLogSlope y z) z := by
  let A (p : ℕ) (w : ℂ) := (1-smoothPerronGeo p w)⁻¹
  let B (p : ℕ) := -(log (p:ℝ):ℂ)*smoothPerronGeo p z/(1-smoothPerronGeo p z)
  have aux (s : Finset ℕ) (hs : ∀ p∈s, p.Prime) :
      HasDerivAt (fun w => ∏ p ∈ s, A p w) ((∏ p ∈ s, A p z)*(∑ p ∈ s, B p)) z := by
    induction s using Finset.induction_on with
    | empty => simpa using hasDerivAt_const z (1:ℂ)
    | @insert p s hp IH =>
      have hpr := hs p (mem_insert_self _ _)
      have H : HasDerivAt (A p) (A p z*B p) z := smoothPerron_factor_hasDerivAt hpr hz
      have Hs := IH (fun q hq => hs q (mem_insert_of_mem hq))
      simp_rw [prod_insert hp,sum_insert hp]
      convert H.mul Hs using 1
      ring
  exact aux _ (fun p hp => (mem_saddlePrimes.mp hp).1)

theorem smoothPerronGeo_ofReal {p : ℕ} (hp : p.Prime) (a : ℝ) :
    smoothPerronGeo p (a:ℂ) = ((p:ℝ)^(-a):ℝ) := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  rw [smoothPerronGeo,rpow_def_of_pos hp0,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Agreement with the independently formalized real Euler product. -/
theorem smoothPerronEuler_ofReal (y s : ℝ) :
    smoothPerronEuler y (s:ℂ) = (friableRealZeta y s : ℂ) := by
  unfold smoothPerronEuler friableRealZeta
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [smoothPerronGeo_ofReal (mem_saddlePrimes.mp hp).1,
    Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one]

theorem smoothPerronLogSlope_ofReal (y : ℝ) {a : ℝ} (ha : 0<a) :
    smoothPerronLogSlope y (a:ℂ) = -(saddlePrimeSum y a : ℂ) := by
  unfold smoothPerronLogSlope saddlePrimeSum
  rw [Complex.ofReal_sum,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro p hp
  have hpr := (mem_saddlePrimes.mp hp).1
  have hp0 : (0:ℝ)<p := by exact_mod_cast hpr.pos
  have hp1 : (1:ℝ)<p := by exact_mod_cast hpr.one_lt
  let R := (p:ℝ)^a
  have hR : 1<R := one_lt_rpow hp1 ha
  rw [smoothPerronGeo_ofReal hpr, rpow_neg hp0.le]
  rw [Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]
  change -(log (p:ℝ):ℂ)*(R:ℂ)⁻¹/(1-(R:ℂ)⁻¹) =
    -((log (p:ℝ):ℂ)/((R:ℂ)-1))
  have h0 : (R:ℂ)≠0 := by exact_mod_cast (zero_lt_one.trans hR).ne'
  have h1 : (R:ℂ)-1≠0 := by exact_mod_cast (sub_pos.mpr hR).ne'
  field_simp

/-- At the checked saddle equation, the actual kernel x^s ζ(s,y)
has vanishing first derivative; no limit theorem enters this identity. -/
theorem smoothPerronKernel_deriv_zero {x y : ℝ} (hx : 1<x) (hy : 2≤y) :
    HasDerivAt (fun z : ℂ => Complex.exp (z*(log x:ℂ)) * smoothPerronEuler y z)
      0 (smoothSaddle x y : ℂ) := by
  let a := smoothSaddle x y
  obtain ⟨ha,he⟩ := smoothSaddle_spec hx hy
  have h₁ : HasDerivAt (fun z : ℂ => Complex.exp (z*(log x:ℂ)))
      (Complex.exp ((a:ℂ)*(log x:ℂ))*(log x:ℂ)) (a:ℂ) := by
    have h := ((hasDerivAt_id (a:ℂ)).mul_const (log x:ℂ)).cexp
    simpa using h
  have h₂ := smoothPerronEuler_hasDerivAt y (z := (a:ℂ)) (by simpa using ha)
  convert h₁.mul h₂ using 1
  rw [smoothPerronLogSlope_ofReal y ha, he]
  ring

/-- The actual second logarithmic derivative, the finite variance
appearing in the source saddle expansion. -/
def smoothPerronLogCurvature (y : ℝ) (z : ℂ) : ℂ :=
  ∑ p ∈ saddlePrimes y, (log (p:ℝ):ℂ)^2 * smoothPerronGeo p z / (1-smoothPerronGeo p z)^2

theorem smoothPerronLogSlope_hasDerivAt (y : ℝ) {z : ℂ} (hz : 0<z.re) :
    HasDerivAt (smoothPerronLogSlope y) (smoothPerronLogCurvature y z) z := by
  let A (p : ℕ) (w : ℂ) := -(log (p:ℝ):ℂ)*smoothPerronGeo p w/(1-smoothPerronGeo p w)
  let B (p : ℕ) := (log (p:ℝ):ℂ)^2 * smoothPerronGeo p z/(1-smoothPerronGeo p z)^2
  have hd (p : ℕ) (hp : p.Prime) : HasDerivAt (A p) (B p) z := by
    let L := (log (p:ℝ):ℂ)
    let G := smoothPerronGeo p z
    have hG : HasDerivAt (smoothPerronGeo p) ((-L)*G) z := smoothPerronGeo_hasDerivAt p z
    have hN : HasDerivAt (fun w => -L*smoothPerronGeo p w) (L^2*G) z := by
      convert hG.const_mul (-L) using 1
      ring
    have hD : HasDerivAt (fun w => 1-smoothPerronGeo p w) (L*G) z := by
      rw [← show 0-(-L*G)=L*G by ring]
      exact (hasDerivAt_const z (1:ℂ)).sub hG
    change HasDerivAt (fun w => -L*smoothPerronGeo p w/(1-smoothPerronGeo p w)) _ _
    have H := hN.div hD (smoothPerron_denom_ne hp hz)
    convert H using 1
    change L^2*G/(1-G)^2 = ((L^2*G)*(1-G)-(-L*G)*(L*G))/(1-G)^2
    congr 1
    ring
  have aggregate (s : Finset ℕ) (hs : ∀ p∈s,p.Prime) :
      HasDerivAt (fun w => ∑ p ∈ s, A p w) (∑ p ∈ s, B p) z := by
    induction s using Finset.induction_on with
    | empty => simpa using hasDerivAt_const z (0:ℂ)
    | @insert p s hp IH =>
      simp_rw [sum_insert hp]
      exact (hd p (hs p (mem_insert_self _ _))).add
        (IH fun q hq => hs q (mem_insert_of_mem hq))
  exact aggregate _ (fun p hp => (mem_saddlePrimes.mp hp).1)

/-- The real variance σ₂ in the source. -/
def smoothPerronRealVariance (y a : ℝ) : ℝ :=
  ∑ p ∈ saddlePrimes y, (log (p:ℝ))^2 * (p:ℝ)^a / ((p:ℝ)^a-1)^2

theorem smoothPerronLogCurvature_ofReal (y : ℝ) {a : ℝ} (ha : 0<a) :
    smoothPerronLogCurvature y (a:ℂ) = (smoothPerronRealVariance y a : ℂ) := by
  unfold smoothPerronLogCurvature smoothPerronRealVariance
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro p hp
  have hpr := (mem_saddlePrimes.mp hp).1
  have hp0 : (0:ℝ)<p := by exact_mod_cast hpr.pos
  have hp1 : (1:ℝ)<p := by exact_mod_cast hpr.one_lt
  let R := (p:ℝ)^a
  have hR : 1<R := one_lt_rpow hp1 ha
  rw [smoothPerronGeo_ofReal hpr, rpow_neg hp0.le,Complex.ofReal_inv,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,
    Complex.ofReal_sub,Complex.ofReal_one]
  change (log (p:ℝ):ℂ)^2*(R:ℂ)⁻¹/(1-(R:ℂ)⁻¹)^2 =
    (log (p:ℝ):ℂ)^2*(R:ℂ)/((R:ℂ)-1)^2
  have h0 : (R:ℂ)≠0 := by exact_mod_cast (zero_lt_one.trans hR).ne'
  have h1 : (R:ℂ)-1≠0 := by exact_mod_cast (sub_pos.mpr hR).ne'
  field_simp


end
end Patience.Sharp
