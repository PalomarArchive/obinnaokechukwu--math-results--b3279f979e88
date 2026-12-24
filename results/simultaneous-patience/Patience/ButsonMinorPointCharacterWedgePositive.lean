module
public import Patience.ButsonMinorPointCharacterExplicitPerron

/-! # Montgomery–Vaughan Lemma 11.2: exact character positivity

This is a right-half-plane identity and inequality. It does not supply
the local zero-sum approximation or yet conclude any zero-free region.
-/

@[expose] public section
namespace Patience.Sharp
open Real Complex
noncomputable section

private theorem wedgeTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) :
    LSeries.term (smoothCharacterMangoldtCoeff χ) s n =
      smoothCharacterMangoldtCoeff χ n*smoothPerronGeo n s := by
  by_cases hn : n=0
  · simp [hn,smoothCharacterMangoldtCoeff]
  rw [LSeries.term_of_ne_zero hn,smoothPerronGeo,div_eq_mul_inv,← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hn),← Complex.ofReal_natCast,
    ← Complex.ofReal_log (show 0≤(n:ℝ) by positivity)]
  congr 2
  ring

private theorem wedgeGeoAdd (n : ℕ) (s t : ℂ) :
    smoothPerronGeo n (s+t)=smoothPerronGeo n s*smoothPerronGeo n t := by
  unfold smoothPerronGeo
  rw [← Complex.exp_add]
  congr 1
  ring

private theorem wedgeGeoDouble (n : ℕ) (t : ℝ) :
    smoothPerronGeo n (((2*t:ℝ):ℂ)*Complex.I)=
      smoothPerronGeo n ((t:ℂ)*Complex.I)^2 := by
  rw [show (((2*t:ℝ):ℂ)*Complex.I)=(t:ℂ)*Complex.I+(t:ℂ)*Complex.I by push_cast; ring,
    wedgeGeoAdd,pow_two]

private theorem wedgeGeoReal (n : ℕ) (a : ℝ) :
    smoothPerronGeo n (a:ℂ) = (Real.exp (-a*Real.log (n:ℝ)):ℂ) := by
  unfold smoothPerronGeo
  rw [Complex.ofReal_exp]
  push_cast
  rfl

private theorem wedgeGeoImagNorm (n : ℕ) (t : ℝ) :
    ‖smoothPerronGeo n ((t:ℂ)*Complex.I)‖=1 := by
  rw [smoothPerronGeo,Complex.norm_exp]
  have hlog : (Complex.log (n:ℂ)).im=0 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_log (Nat.cast_nonneg n),Complex.ofReal_im]
  simp [Complex.mul_re,Complex.mul_im,Complex.neg_re,hlog]

private theorem wedgeTerms_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (a t : ℝ) (n : ℕ) :
    0 ≤ (3*LSeries.term (smoothCharacterMangoldtCoeff (1:DirichletCharacter ℂ q)) (a:ℂ) n
      +4*LSeries.term (smoothCharacterMangoldtCoeff χ) (smoothPerronLine a t) n
      +LSeries.term (smoothCharacterMangoldtCoeff (χ^2)) (smoothPerronLine a (2*t)) n).re := by
  let z := (n:ZMod q)
  let E := smoothPerronGeo n ((t:ℂ)*Complex.I)
  let w := χ z*E
  let W := ArithmeticFunction.vonMangoldt n*Real.exp (-a*Real.log (n:ℝ))
  have hW : 0≤W := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
  have hP : (χ^2) z=χ z^2 := MulChar.pow_apply' χ (by norm_num) z
  simp only [wedgeTerm,smoothCharacterMangoldtCoeff,smoothPerronLine,wedgeGeoAdd,
    wedgeGeoDouble,wedgeGeoReal]
  change 0 ≤ (3*(((1:DirichletCharacter ℂ q) z*(ArithmeticFunction.vonMangoldt n:ℂ))*
      (Real.exp (-a*Real.log (n:ℝ)):ℂ))+
      4*((χ z*(ArithmeticFunction.vonMangoldt n:ℂ))*
        ((Real.exp (-a*Real.log (n:ℝ)):ℂ)*E))+
      ((χ^2) z*(ArithmeticFunction.vonMangoldt n:ℂ))*
        ((Real.exp (-a*Real.log (n:ℝ)):ℂ)*E^2)).re
  rw [hP,show
    3*(((1:DirichletCharacter ℂ q) z*(ArithmeticFunction.vonMangoldt n:ℂ))*
         (Real.exp (-a*Real.log (n:ℝ)):ℂ))+
      4*((χ z*(ArithmeticFunction.vonMangoldt n:ℂ))*
        ((Real.exp (-a*Real.log (n:ℝ)):ℂ)*E))+
      (χ z^2*(ArithmeticFunction.vonMangoldt n:ℂ))*
        ((Real.exp (-a*Real.log (n:ℝ)):ℂ)*E^2) =
      (W:ℂ)*(3*(1:DirichletCharacter ℂ q) z+4*w+w^2) by unfold W w; push_cast; ring]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply mul_nonneg hW
  by_cases hz : IsUnit z
  · have hχ : ‖χ z‖=1 := by simpa only [hz.unit_spec] using χ.unit_norm_eq_one hz.unit
    have h₁ : (1:DirichletCharacter ℂ q) z=1 := by
      simpa only [hz.unit_spec] using
        (MulChar.one_apply_coe (R':=ℂ) hz.unit)
    have hn : ‖w‖=1 := by unfold w; rw [norm_mul,hχ,wedgeGeoImagNorm,one_mul]
    have hi := Complex.sq_norm_sub_sq_re w
    rw [hn,one_pow] at hi
    rw [h₁,pow_two]
    norm_num [Complex.add_re,Complex.mul_re]
    nlinarith [sq_nonneg (1+w.re)]
  · have hχ : χ z=0 := χ.map_nonunit hz
    have h₁ : (1:DirichletCharacter ℂ q) z=0 := (1:DirichletCharacter ℂ q).map_nonunit hz
    simp [hχ,h₁,w]

private theorem wedgeLine_re (a t : ℝ) : (smoothPerronLine a t).re=a := by
  simp [smoothPerronLine,Complex.add_re,Complex.mul_re]

/-- Literal nonnegative logarithmic-derivative combination of
Montgomery–Vaughan, Lemma 11.2, for the actual ordinary L-functions. -/
theorem smoothCharacterWedge_positive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ℝ} (ha : 1<a) (t : ℝ) :
    0 ≤ (3*smoothCharacterMangoldtLogDerivative (1:DirichletCharacter ℂ q) (a:ℂ)
      +4*smoothCharacterMangoldtLogDerivative χ (smoothPerronLine a t)
      +smoothCharacterMangoldtLogDerivative (χ^2) (smoothPerronLine a (2*t))).re := by
  let f := LSeries.term (smoothCharacterMangoldtCoeff (1:DirichletCharacter ℂ q)) (a:ℂ)
  let g := LSeries.term (smoothCharacterMangoldtCoeff χ) (smoothPerronLine a t)
  let h := LSeries.term (smoothCharacterMangoldtCoeff (χ^2)) (smoothPerronLine a (2*t))
  have ha₀ : 1<(a:ℂ).re := by simpa only [Complex.ofReal_re] using ha
  have ha₁ : 1<(smoothPerronLine a t).re := by rwa [wedgeLine_re]
  have ha₂ : 1<(smoothPerronLine a (2*t)).re := by rwa [wedgeLine_re]
  have hf : Summable f := DirichletCharacter.LSeriesSummable_twist_vonMangoldt _ ha₀
  have hg : Summable g := DirichletCharacter.LSeriesSummable_twist_vonMangoldt _ ha₁
  have hh : Summable h := DirichletCharacter.LSeriesSummable_twist_vonMangoldt _ ha₂
  rw [smoothCharacterMangoldtLogDerivative_eq_LSeries _ ha₀,
    smoothCharacterMangoldtLogDerivative_eq_LSeries _ ha₁,
    smoothCharacterMangoldtLogDerivative_eq_LSeries _ ha₂]
  change 0 ≤ (3*(∑'n,f n)+4*(∑'n,g n)+(∑'n,h n)).re
  rw [← hf.tsum_mul_left (3:ℂ),← hg.tsum_mul_left (4:ℂ),
    ← (hf.mul_left (3:ℂ)).tsum_add (hg.mul_left (4:ℂ)),
    ← ((hf.mul_left (3:ℂ)).add (hg.mul_left (4:ℂ))).tsum_add hh,
      Complex.re_tsum (((hf.mul_left (3:ℂ)).add (hg.mul_left (4:ℂ))).add hh)]
  exact tsum_nonneg (wedgeTerms_nonneg χ a t)

end
end Patience.Sharp
