module
public import Patience.ButsonMinorPointCharacterPrimeBound

/-! # Exact prime-to-Mangoldt bridge for the exceptional-character input

The signed explicit formula is used on the actual Λ(n)χ(n) sum in
Harper §3.3, p. 17. Both finite sums and their prime-power error are
formalized here; the quantitative signed explicit formula is separate.
-/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology Chebyshev
noncomputable section

/-- Literal real part of the signed von Mangoldt sum up to y. -/
def smoothCharacterPsi {m : ℕ} (χ : DirichletCharacter ℂ m) (y : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n*(χ (n:ZMod m)).re

/-- The signed prime-power correction costs at most the untwisted
nonnegative prime-power mass. This uses the actual χ(n), not a model. -/
theorem smoothCharacterPsi_sub_theta_abs_le {m : ℕ}
    (χ : DirichletCharacter ℂ m) (y : ℝ) :
    |smoothCharacterPsi χ y-smoothCharacterTheta χ y|≤ψ y-θ y := by
  classical
  let S := Ioc 0 ⌊y⌋₊
  have hP : S.filter Nat.Prime = saddlePrimes y := by
    ext n
    rw [Finset.mem_filter,Finset.mem_Ioc,mem_saddlePrimes]
    constructor
    · rintro ⟨⟨_,hn⟩,hp⟩
      have hy : 0≤y := by
        by_contra! h
        simp [Nat.floor_eq_zero.mpr (show y<1 by linarith)] at hn
        exact hp.ne_zero (by omega)
      exact ⟨hp,(Nat.le_floor_iff hy).mp hn⟩
    · rintro ⟨hp,hn⟩
      exact ⟨⟨hp.pos,Nat.le_floor hn⟩,hp⟩
  have hPrime : (∑ n ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt n*(χ (n:ZMod m)).re) =
      smoothCharacterTheta χ y := by
    unfold smoothCharacterTheta
    rw [← hP]
    apply Finset.sum_congr rfl
    intro n hn
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2,mul_comm]
  have hSplit := Finset.sum_filter_add_sum_filter_not S Nat.Prime
    (fun n => ArithmeticFunction.vonMangoldt n*(χ (n:ZMod m)).re)
  rw [hPrime] at hSplit
  change _ + _ = smoothCharacterPsi χ y at hSplit
  rw [← hSplit,add_sub_cancel_left,Chebyshev.psi_sub_theta_eq_sum_not_prime]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro n _
  have hN : |(χ (n:ZMod m)).re|≤1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  have hΛ : 0≤ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_mul,abs_of_nonneg hΛ]
  exact mul_le_of_le_one_right hΛ hN

/-- Both central and noncentral actual order-two Euler factors are
small once the signed explicit formula gives the stated weak upper
bound on the actual Mangoldt sum. The upper bound, not merely the
existence of an exceptional zero, remains a hypothesis. -/
theorem smoothCharacterEuler_order_two_of_signed_psi {b B M : ℝ}
    (hb : b<1) (hB : 0≤B) (hM : 0≤M) :
    ∀ᶠ y : ℝ in atTop, ∀ (a t : ℝ) (m : ℕ) (χ : DirichletCharacter ℂ m),
      0<a → a≤b → 0<m → (m:ℝ)≤y^B → χ^2=1 →
      |2*t|≤√y → smoothCharacterPsi χ y≤(log 2/16)*y →
      ‖smoothCharacterEuler y χ ((a:ℂ)+(t:ℂ)*Complex.I)‖ ≤
        ‖smoothCharacterEuler y (1 : DirichletCharacter ℂ m) (a:ℂ)‖ * y^(-M) := by
  have hLog := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (show (0:ℝ)<1/2 by norm_num)).bound
    (c:=log 2/32) (by positivity)
  filter_upwards [smoothCharacterEuler_order_two_restricted_central_of_theta hb hB hM,
    smoothCharacterEuler_order_two_restricted_long hb hB hM,hLog,eventually_ge_atTop (2:ℝ)]
    with y hc hl hLog hy a t m χ ha hab hm hmy hχ hT hΨ
  by_cases ht : (log y)⁻¹≤|2*t|
  · exact hl a t m χ ha hab hm hmy hχ ht hT
  · have ht' : |2*t|≤(log y)⁻¹ := le_of_lt (lt_of_not_ge ht)
    apply hc a t m χ ha hab hm hmy hχ ht'
    have hL : 0≤log y := log_nonneg (by linarith)
    have hLog' : log y≤(log 2/32)*√y := by
      simpa only [rpow_one,← sqrt_eq_rpow,Real.norm_eq_abs,abs_of_nonneg hL,
        abs_of_nonneg (sqrt_nonneg y)] using hLog
    have hPe := smoothCharacterPsi_sub_theta_abs_le χ y
    have hAbs := (abs_le.mp hPe).1
    have hErr := Chebyshev.psi_sub_theta_le (by linarith : 1≤y)
    have hE : 2*√y*log y≤(log 2/16)*y := by
      calc
        _ ≤ 2*√y*((log 2/32)*√y) := mul_le_mul_of_nonneg_left hLog' (by positivity)
        _ = _ := by
          calc
            _ = (log 2/16)*(√y)^2 := by ring
            _ = _ := by rw [sq_sqrt (by linarith)]
    linarith only [hΨ,hAbs,hErr,hE]

end
end Patience.Sharp
