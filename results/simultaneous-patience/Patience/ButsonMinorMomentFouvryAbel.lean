module
public import Patience.ButsonMinorPointGeometry
public import Patience.ButsonMinorPointFactorSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The literal finite summation by parts used after the rational
wave estimate in Fouvry–Tenenbaum, Theorem 13. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- Finite summation by parts on a true consecutive interval. -/
theorem fouvry_finite_abel (N : ℕ) (a g : ℕ → ℂ) :
    (∑ n∈range N, a n*g n) =
      (∑ n∈range N,a n)*g N + ∑ n∈range N, (∑ j∈range (n+1),a j)*(g n-g (n+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ,Finset.sum_range_succ (n:=N)]
    simp_rw [Finset.sum_range_succ]
    ring

private theorem fouvry_phase_step_norm_le (t β : ℝ) :
    ‖smoothCircleChar (t+β)-smoothCircleChar t‖≤2*π*|β| := by
  have hc : smoothCircleChar (t+β)=smoothCircleChar t*smoothCircleChar β := by
    simp only [smoothCircleChar,Complex.ofReal_add,mul_add,Complex.exp_add]
  have h1 : ‖smoothCircleChar t‖=1 := by simp [smoothCircleChar,Complex.norm_exp,Complex.mul_re]
  have hx : smoothCircleChar β = Complex.exp (Complex.I*((2*π*β : ℝ):ℂ)) := by
    simp only [smoothCircleChar,Complex.ofReal_mul,Complex.ofReal_ofNat]
    congr 1
    ring
  rw [hc,←mul_sub_one,norm_mul,h1,one_mul,hx,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  have h : |Real.sin (π*β)|≤|π*β| := Real.abs_sin_le_abs
  rw [show ((2*π*β:ℝ)/2)=π*β by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [abs_mul,abs_of_pos pi_pos] at h
  nlinarith

/-- Rational-to-nearby phase transfer with the actual uniform
partial-sum bound and the source factor 1+O(N·|β|). -/
theorem fouvry_abel_phase_transfer (N : ℕ) (a : ℕ → ℂ) (β : ℝ) {K : ℝ}
    (hK : 0≤K) (h : ∀ k≤N, ‖∑ n∈range k, a n‖≤K) :
    ‖∑ n∈range N, a n*smoothCircleChar ((n:ℝ)*β)‖ ≤
      K*(1+2*π*N*|β|) := by
  let g (n : ℕ) := smoothCircleChar ((n:ℝ)*β)
  have hg (n : ℕ) : ‖g n‖=1 := by simp [g,smoothCircleChar,Complex.norm_exp,Complex.mul_re]
  have hstep (n : ℕ) : ‖g n-g (n+1)‖≤2*π*|β| := by
    rw [norm_sub_rev]
    simpa only [g,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using
      fouvry_phase_step_norm_le ((n:ℝ)*β) β
  change ‖∑ n∈range N, a n*g n‖≤_
  rw [fouvry_finite_abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,hg, mul_one]
  have hs :
      ‖∑ n∈range N, (∑ j∈range (n+1),a j)*(g n-g (n+1))‖ ≤
      ∑ _n∈range N, K*(2*π*|β|) := by
    refine (norm_sum_le _ _).trans (sum_le_sum (fun n hn => ?_))
    rw [norm_mul]
    exact mul_le_mul (h (n+1) (mem_range.mp hn)) (hstep n) (norm_nonneg _) hK
  refine (add_le_add (h N le_rfl) hs).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring


/-- Actual friable wave perturbation from a uniform bound on its
genuine rational partial sums. This is the source's summation by
parts step, not an assumption on the perturbed wave. -/
theorem fouvry_smoothCircleWave_phase_transfer (X : ℕ) (y α β : ℝ) {K : ℝ}
    (hK : 0≤K) (h : ∀ M≤X, ‖smoothCircleWave M y α‖≤K) :
    ‖smoothCircleWave X y (α+β)‖ ≤ K*(1+2*π*(X+1)*|β|) := by
  classical
  let a (n : ℕ) : ℂ := if n∈friables X y then smoothCircleChar ((n:ℝ)*α) else 0
  have hp (k : ℕ) (hk : k≤X+1) : ‖∑ n∈range k, a n‖≤K := by
    cases k with
    | zero => simpa using hK
    | succ M =>
      have hM : M≤X := by omega
      have hs : (range (M+1)).filter (fun n => n∈friables X y) = friables M y := by
        ext n
        simp only [mem_filter,mem_range,mem_friables_iff]
        constructor
        · rintro ⟨hn,_,hp0,hsmooth⟩
          exact ⟨Nat.le_of_lt_succ hn,hp0,hsmooth⟩
        · rintro ⟨hn,hp0,hsmooth⟩
          exact ⟨Nat.lt_succ_of_le hn,hn.trans hM,hp0,hsmooth⟩
      change ‖∑ n∈range (M+1), if n∈friables X y then smoothCircleChar ((n:ℝ)*α) else 0‖≤K
      rw [←Finset.sum_filter,hs]
      exact h M hM
  have he : (∑ n∈range (X+1), a n*smoothCircleChar ((n:ℝ)*β)) =
      smoothCircleWave X y (α+β) := by
    have hh (n : ℕ) : a n*smoothCircleChar ((n:ℝ)*β) =
        if n∈friables X y then smoothCircleChar ((n:ℝ)*(α+β)) else 0 := by
      by_cases hn : n∈friables X y
      · simp only [a,ite_eq_left hn,smoothCircleChar,mul_add,Complex.ofReal_add,
          Complex.exp_add]
      · simp only [a,ite_eq_right hn,zero_mul]
    simp_rw [hh]
    rw [←Finset.sum_filter,smoothCircleWave]
    refine sum_congr ?_ (fun n _ => rfl)
    ext n
    simp only [mem_filter,mem_range]
    exact ⟨fun hn => hn.2,fun hn => ⟨Nat.lt_succ_of_le (mem_friables_iff.mp hn).1,hn⟩⟩
  rw [←he]
  exact_mod_cast fouvry_abel_phase_transfer (X+1) a β hK hp

end
end Patience.Sharp
