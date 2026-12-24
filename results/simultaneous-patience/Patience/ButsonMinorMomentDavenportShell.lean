module
public import Patience.ButsonMinorMomentDavenportHarmonic

/-! Davenport's real square-root expression on a shifted dyadic
shape, with true variable upper row endpoints. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The rational bilinear estimate for a shifted consecutive row
interval, coefficients of norm at most one, and point-dependent
integer prefix length. The product M·H is the true rectangular
covering scale of the dyadic shell. -/
theorem davenportShiftedShell_le {q : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    {M H : ℕ} (hM : 0<M) (hH : 0<H) (m₀ : ℕ) (A : ℕ → ℕ)
    (hA : ∀ m∈range M, A m≤H) (b : ℕ → ℂ)
    (hb : ∀ h∈range H, ‖b h‖≤1) :
    (∑ m∈range M, ‖davenportBlockWave u (A m) b (m+m₀)‖) ≤
      (1+2*∑ j∈Ico 1 H, 1/(j:ℝ)) *
        ((M:ℝ)*H)*Real.sqrt (1/(q:ℝ)+1/(M:ℝ)+1/(H:ℝ)+q/((M:ℝ)*H)) := by
  let : NeZero H := ⟨hH.ne'⟩
  let β (h : ℕ) := b h * ZMod.stdAddChar ((m₀:ZMod q)*u.val*(h:ZMod q))
  have hnorm (h : ℕ) : ‖β h‖=‖b h‖ := by
    simp only [β,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
  have he (m : ℕ) : davenportBlockWave u (A m) b (m+m₀) =
      davenportBlockWave u (A m) β m := by
    unfold davenportBlockWave
    refine sum_congr rfl (fun h _ => ?_)
    simp only [Nat.cast_add,add_mul,AddChar.map_add_eq_mul,β]
    ring
  have hnq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hnm : (0:ℝ)<M := by exact_mod_cast hM
  have hnh : (0:ℝ)<H := by exact_mod_cast hH
  have hdivM : ((M/q+1:ℕ):ℝ)≤(M:ℝ)/q+1 := by
    push_cast
    refine add_le_add ?_ le_rfl
    exact (le_div_iff₀ hnq).2 (by exact_mod_cast Nat.div_mul_le_self M q)
  have hdivH : ((H/q+1:ℕ):ℝ)≤(H:ℝ)/q+1 := by
    push_cast
    refine add_le_add ?_ le_rfl
    exact (le_div_iff₀ hnq).2 (by exact_mod_cast Nat.div_mul_le_self H q)
  have hb2 : (∑ h∈range H, ‖β h‖^2)≤(H:ℝ) := by
    have hh := sum_le_sum (s:=range H) (fun h hh => pow_le_pow_left₀ (norm_nonneg (b h)) (hb h hh) 2)
    simpa [hnorm] using hh
  have hs : (M:ℝ)*((M/q+1:ℕ):ℝ)*q*((H/q+1:ℕ):ℝ)*(∑ h∈range H, ‖β h‖^2) ≤
      ((M:ℝ)*H)^2*(1/(q:ℝ)+1/(M:ℝ)+1/(H:ℝ)+q/((M:ℝ)*H)) := by
    calc
      _ ≤ (M:ℝ)*((M:ℝ)/q+1)*q*((H:ℝ)/q+1)*H := by
        gcongr
      _ = _ := by
        field_simp
        ring
  simp_rw [he]
  have h := davenportVariableRows_harmonic (L:=H) u M H le_rfl A hA β
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) ?_).trans_eq ?_)
  · exact add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => by positivity)))
  · rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    ring

end
end Patience.Sharp
