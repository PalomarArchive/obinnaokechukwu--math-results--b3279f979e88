module
public import Patience.ButsonMinorPointCharacterMangoldtMass
public import Patience.ButsonMinorPointCharacterMangoldtNear

/-! # Quantitative actual initial Mangoldt Perron remainder

The ordinary cone is not yet moved: only the signed Perron truncation
on its original line right of one is estimated. The two near endpoint
integers are retained explicitly. Montgomery–Vaughan, ch. 11 §11.3.
-/

@[expose] public section
namespace Patience.Sharp
open Real Finset
noncomputable section

private theorem weight_nonneg (T z : ℝ) (hT : 0<T) : 0≤smoothPerronErrorWeight T z := by
  unfold smoothPerronErrorWeight
  split_ifs <;> positivity

private theorem far_weight {x n T : ℝ} (hx : 0<x) (hn : 0<n) (hT : 0<T)
    (h : ¬(x/2≤n ∧ n≤2*x)) :
    smoothPerronErrorWeight T (x/n)≤(T*log 2)⁻¹ := by
  have hlog : 0<log (2:ℝ) := log_pos one_lt_two
  have hh : log 2≤|log (x/n)| := by
    push Not at h
    rcases lt_or_ge n (x/2) with hlo | hlo
    · have hr : (2:ℝ)≤x/n := (le_div_iff₀ hn).mpr (by linarith)
      exact (log_le_log (by norm_num) hr).trans (le_abs_self _)
    · have hhi := h hlo
      have hr : (2:ℝ)≤n/x := (le_div_iff₀ hx).mpr (by linarith)
      have hl : log (n/x)=-log (x/n) := by
        rw [log_div hn.ne' hx.ne',log_div hx.ne' hn.ne']
        ring
      exact (log_le_log (by norm_num : (0:ℝ)<2) hr).trans (hl ▸ neg_le_abs _)
  have hz : x/n≠1 := by
    intro hz
    rw [hz,log_one,abs_zero] at hh
    linarith
  rw [smoothPerronErrorWeight,ite_eq_right hz]
  exact (min_le_right _ _).trans (inv_anti₀ (by positivity)
    (mul_le_mul_of_nonneg_left hh hT.le))

private theorem mass_summable {a : ℝ} (ha : 1<a) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-a)) := by
  have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s:=(a:ℂ)) (by simpa only [Complex.ofReal_re] using ha)
  unfold LSeriesSummable at hs
  apply hs.norm.congr
  intro n
  by_cases hn : n=0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ)<n by exact_mod_cast Nat.pos_of_ne_zero hn),
    Complex.ofReal_re,rpow_neg (by positivity),div_eq_mul_inv]

/-- Quantitative positive scalar envelope used for both ordinary
and vertically shifted Mangoldt truncation. -/
theorem smoothMangoldtPerron_positive_envelope {x a T : ℝ} (hx : 1≤x)
    (ha : 1<a) (haU : a≤2) (hT : 0<T) :
    2*x^a*(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-a))*
      smoothPerronErrorWeight T (x/(n:ℝ))) ≤
      2*x^a*(T*log 2)⁻¹*(a*(log 4+4)/(a-1))+
        (8*log (2*x))*(2+2*(2*x/T)*(1+log (2*x))) := by
  have hx₀ : 0<x := zero_lt_one.trans_le hx
  have ha₀ : 0≤a := by linarith
  have hlog : 0<log (2*x) := log_pos (by linarith)
  let s := (Icc 1 ⌊2*x⌋₊).filter (fun n : ℕ => x/2≤(n:ℝ))
  let c (n : ℕ) := ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-a)
  let w (n : ℕ) := smoothPerronErrorWeight T (x/(n:ℝ))
  let D := (T*log 2)⁻¹
  let G (n : ℕ) := (2*x^a)*(c n*w n)
  let R (n : ℕ) := ((2*x^a)*D)*c n
  let L (n : ℕ) := if n∈s then (8*log (2*x))*w n else 0
  have hD : 0≤D := by
    have hh : 0<log (2:ℝ) := log_pos one_lt_two
    unfold D
    positivity
  have hc0 (n : ℕ) : 0≤c n := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (rpow_nonneg (Nat.cast_nonneg n) _)
  have hw0 (n : ℕ) : 0≤w n := weight_nonneg _ _ hT
  have hR0 (n : ℕ) : 0≤R n := mul_nonneg (mul_nonneg (by positivity) hD) (hc0 n)
  have hG0 (n : ℕ) : 0≤G n := mul_nonneg (by positivity) (mul_nonneg (hc0 n) (hw0 n))
  have hGLR (n : ℕ) : G n ≤ R n + L n := by
    by_cases hn : n=0
    · simp [hn,G,R,L,c,s]
    have hn₀ : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    by_cases hns : n∈s
    · rcases mem_filter.mp hns with ⟨hi,hlo⟩
      have hiU := (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hi).2
      have hd : x/(n:ℝ)≤2 := (div_le_iff₀ hn₀).mpr (by linarith)
      have hp : x^a*(n:ℝ)^(-a)=(x/(n:ℝ))^a := by
        rw [div_rpow hx₀.le hn₀.le,rpow_neg hn₀.le,div_eq_mul_inv]
      have h4 : (x/(n:ℝ))^a≤4 := by
        calc _ ≤ (2:ℝ)^a := rpow_le_rpow (by positivity) hd ha₀
             _ ≤ (2:ℝ)^(2:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) haU
             _ = 4 := by norm_num
      have hl : ArithmeticFunction.vonMangoldt n≤log (2*x) :=
        ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log hn₀ hiU)
      have hnear : G n≤L n := by
        dsimp only [G,L,c]
        rw [ite_eq_left hns]
        calc
          _ = 2*((x/(n:ℝ))^a*ArithmeticFunction.vonMangoldt n)*w n := by rw [← hp]; ring
          _ ≤ _ := by
            have hmul := mul_le_mul h4 hl ArithmeticFunction.vonMangoldt_nonneg (by norm_num : (0:ℝ)≤4)
            nlinarith [mul_le_mul_of_nonneg_right hmul (hw0 n)]
      linarith [hR0 n]
    · have hfar : ¬(x/2≤(n:ℝ) ∧ (n:ℝ)≤2*x) := by
        rintro ⟨hlo,hhi⟩
        exact hns (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn,Nat.le_floor hhi⟩,hlo⟩)
      have hfar' : w n≤D := far_weight hx₀ hn₀ hT hfar
      dsimp only [G,R,L]
      rw [ite_eq_right hns,add_zero]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfar' (hc0 n))
        (by positivity : 0≤2*x^a)).trans_eq (by ring)
  have hc : Summable c := mass_summable ha
  have hR : Summable R := hc.mul_left _
  have hL : Summable L := summable_of_ne_finset_zero (s := s)
    (fun n hn => ite_eq_right hn)
  have hG : Summable G := (hR.add hL).of_nonneg_of_le hG0 hGLR
  have hGR : (∑' n,G n)≤(∑' n,R n)+(∑' n,L n) := by
    rw [← hR.tsum_add hL]
    exact hG.tsum_le_tsum hGLR (hR.add hL)
  have hG' : (∑' n,G n)=(2*x^a)*∑' n,c n*w n := tsum_mul_left
  have hR' : (∑' n,R n)≤(2*x^a)*D*(a*(log 4+4)/(a-1)) := by
    unfold R
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (smoothMangoldtMass_le ha) (mul_nonneg (by positivity) hD)
  have hL' : (∑' n,L n)≤(8*log (2*x))*(2+2*(2*x/T)*(1+log (2*x))) := by
    rw [tsum_eq_sum (s:=s) (fun n hn => show L n=0 from ite_eq_right hn)]
    have he : (∑ n ∈ s,L n)=(8*log (2*x))*∑ n ∈ s,w n := by
      rw [mul_sum]
      exact sum_congr rfl (fun n hn => ite_eq_left hn)
    rw [he]
    exact mul_le_mul_of_nonneg_left
      (smoothPerronErrorWeight_near_sum hx hT s (filter_subset _ _)) (by positivity)
  rw [← hG']
  exact hGR.trans (add_le_add hR' hL')

/-- Direct quantitative bound for the actual signed Mangoldt remainder.
No restriction on the conductor, real cutoff versus integer cutoff, or
any Dirichlet zero. Abscissa a may be specialized to 1+1/log x. -/
theorem smoothCharacterMangoldtContour_count_quantitative {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) {x a T : ℝ} (hx : 1≤x) (ha : 1<a) (haU : a≤2)
    (hT : 0<T) :
    ‖smoothCharacterMangoldtContour x a T χ-smoothCharacterMangoldtSum χ x‖ ≤
      2*x^a*(T*log 2)⁻¹*(a*(log 4+4)/(a-1))+
        (8*log (2*x))*(2+2*(2*x/T)*(1+log (2*x))) := by
  exact (smoothCharacterMangoldtContour_count_error χ (zero_lt_one.trans_le hx) ha hT).trans
    (smoothMangoldtPerron_positive_envelope hx ha haU hT)

end
end Patience.Sharp
