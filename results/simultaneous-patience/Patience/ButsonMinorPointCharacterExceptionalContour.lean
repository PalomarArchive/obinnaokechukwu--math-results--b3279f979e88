module
public import Patience.ButsonMinorPointCharacterMangoldt
public import Patience.ButsonMinorPointCharacterPolylog

/-! # Restricted exceptional-character contour from the signed prime input
Harper §3.3, pp. 16–17, in the fixed-polylogarithmic regime. This
does not assume an asymptotic for ψ(x,y;χ); only the stated upper
bound on the signed prime-power count is carried forward.
-/

@[expose] public section
namespace Patience.Sharp
open Finset MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

theorem smoothCharacterEuler_principal_norm_le_zeta (y : ℝ) (m : ℕ) {a : ℝ} (ha : 0<a) :
    ‖smoothCharacterEuler y (1 : DirichletCharacter ℂ m) (a:ℂ)‖≤friableRealZeta y a := by
  unfold smoothCharacterEuler friableRealZeta
  rw [norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p hp
  have hp' := (mem_saddlePrimes.mp hp).1
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp'.one_lt
  have hp0 : (0:ℝ)<p := zero_lt_one.trans hp1
  have hG : smoothPerronGeo p (a:ℂ)=(((p:ℝ)^(-a):ℝ):ℂ) := by
    rw [smoothPerronGeo,rpow_def_of_pos hp0,Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hlt : (p:ℝ)^(-a)<1 := rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos ha)
  by_cases hd : p∣m
  · have hnu : ¬IsUnit (p:ZMod m) := by
      rw [ZMod.isUnit_iff_coprime,Nat.Prime.coprime_iff_not_dvd hp']
      exact not_not.mpr hd
    simp only [(1:DirichletCharacter ℂ m).map_nonunit hnu,zero_mul,sub_zero,inv_one,norm_one]
    exact (one_le_inv₀ (sub_pos.mpr hlt)).mpr (by linarith [rpow_nonneg hp0.le (-a)])
  · have hu : IsUnit (p:ZMod m) := by
      rwa [ZMod.isUnit_iff_coprime,Nat.Prime.coprime_iff_not_dvd hp']
    rw [MulChar.one_apply hu,one_mul,hG,norm_inv,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hlt)]

/-- Direct norm estimate for the actual bounded-height contour.
The ζ-normalized product damping is a stated premise of this lemma. -/
theorem smoothCharacterContour_norm_le_of_damping {x y a T η : ℝ}
    (hx : 0<x) (ha : 0<a) (hT : 0≤T) (hη : 0≤η)
    {m : ℕ} (χ : DirichletCharacter ℂ m)
    (h : ∀ t : ℝ, |t|≤T →
      ‖smoothCharacterEuler y χ (smoothPerronLine a t)‖≤η*friableRealZeta y a) :
    ‖smoothCharacterContour x y a T χ‖ ≤ x^a*friableRealZeta y a*(η*T/(π*a)) := by
  let S := Icc (-T) T
  let f (t : ℝ) := Complex.exp (smoothPerronLine a t*(log x:ℂ))*
    smoothCharacterEuler y χ (smoothPerronLine a t)/smoothPerronLine a t
  have hz (t : ℝ) : (smoothPerronLine a t).re=a := by
    simp [smoothPerronLine,Complex.add_re,Complex.mul_re]
  have hF (t : ℝ) (ht : t∈S) : ‖f t‖≤x^a*(η*friableRealZeta y a)/a := by
    have ht' : |t|≤T := abs_le.mpr ht
    have hza : a≤‖smoothPerronLine a t‖ := by
      simpa only [hz] using Complex.re_le_norm (smoothPerronLine a t)
    unfold f
    rw [norm_div,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,hz,mul_comm a,← rpow_def_of_pos hx]
    exact div_le_div₀ (mul_nonneg (rpow_nonneg hx.le _) (mul_nonneg hη (friableRealZeta_pos y ha).le))
      (mul_le_mul_of_nonneg_left (h t ht') (by positivity)) ha hza
  have hInt : ‖∫ t in S,f t‖ ≤ (x^a*(η*friableRealZeta y a)/a)*(2*T) := by
    refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hF).trans_eq ?_
    rw [Real.volume_real_Icc_of_le (by linarith : -T≤T)]
    ring
  unfold smoothCharacterContour
  change ‖(2*(π:ℂ))⁻¹*(∫ t in S,f t)‖≤_
  rw [norm_mul,norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  rw [show ‖(2:ℂ)‖=2 by norm_num]
  exact (mul_le_mul_of_nonneg_left hInt (by positivity)).trans_eq (by ring)

/-- Restricted exceptional branch, using only a one-sided signed
Mangoldt bound as its remaining arithmetic premise. For the actual
finite contour the claimed y-power saving is explicit. -/
theorem smoothCharacterContour_exceptional_of_signed_psi {b B M : ℝ}
    (hb : b<1) (hB : 0≤B) (hM : 0≤M) :
    ∀ᶠ y : ℝ in atTop, ∀ (x a T : ℝ) (m : ℕ) (χ : DirichletCharacter ℂ m),
      0<x → 0<a → a≤b → 0≤T → 2*T≤√y →
      0<m → (m:ℝ)≤y^B → χ^2=1 →
      smoothCharacterPsi χ y≤(log 2/16)*y →
      ‖smoothCharacterContour x y a T χ‖ ≤
        x^a*friableRealZeta y a*(y^(-M)*T/(π*a)) := by
  filter_upwards [smoothCharacterEuler_order_two_of_signed_psi hb hB hM,
    eventually_ge_atTop (2:ℝ)] with y hProd hy x a T m χ hx ha hab hT hTy hm hmy hχ hψ
  refine smoothCharacterContour_norm_le_of_damping hx ha hT (by positivity) χ ?_
  intro t ht
  have ht' : |2*t|≤√y := by
    rw [abs_mul,show |(2:ℝ)|=2 by norm_num]
    exact (mul_le_mul_of_nonneg_left ht (by norm_num)).trans hTy
  have h := hProd a t m χ ha hab hm hmy hχ ht' hψ
  have h' := (mul_le_mul_of_nonneg_right
    (smoothCharacterEuler_principal_norm_le_zeta y m ha) (rpow_nonneg (show 0≤y by linarith) (-M)))
  change ‖smoothCharacterEuler y χ ((a:ℂ)+(t:ℂ)*Complex.I)‖ ≤ y^(-M)*friableRealZeta y a
  simpa only [mul_comm (friableRealZeta y a) (y^(-M))] using h.trans h'

end
end Patience.Sharp
