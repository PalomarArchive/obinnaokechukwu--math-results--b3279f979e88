module
public import Patience.ButsonMajorPerronMellinTaylor
public import Patience.ButsonMajorPerronGaussianKernelError

/-! # Genuine signed weighted central error before Gaussian integration -/

@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

/-- Subtracting the true constant Mellin coefficient before the
Gaussian comparison leaves only an odd first-order contribution.
The actual residual carries the source frequency decay and is
dominated by the second and fourth Gaussian moments. -/
theorem smoothPerron_weighted_pointwise_central {b ε : ℝ} (hε : 0<ε) (hb : ε<b) :
    ∃ C : ℝ, 0<C ∧ ∀ x y ell τ : ℝ, 1<x → 2≤y → 1≤log y →
      b≤smoothSaddle x y → smoothSaddle x y≤1 → |τ| * log y≤1 →
      let a := smoothSaddle x y
      let V := smoothPerronRealVariance y a
      let d := 1-(2:ℝ)^(-b)
      let c := min (2/π^2/(1+d⁻¹^2)) (1/2)
      let z := smoothPerronLine a τ
      let L := smoothMellinMoment ell 0 (a:ℂ)+(a:ℂ)*smoothMellinMoment ell 1 (a:ℂ)
      ‖smoothPerronSignedKernel x y τ*(smoothMellinWave ell z-smoothMellinWave ell (a:ℂ))-
        ((exp (-(V*τ^2/2)):ℝ):ℂ)*((τ:ℂ)*Complex.I*L)‖ ≤
          C*(1+|ell|)^(ε-a)*exp (-c*V*τ^2)*(τ^2+(log y)*V*τ^4) := by
  have hb₀ : 0<b := hε.trans hb
  obtain ⟨M,hM,hPhi⟩ := smoothMellinWave_oscillatory_two_derivatives hε hb
  obtain ⟨T,hT,hTaylor⟩ := smoothMellinWave_signed_taylor hε hb
  let d := 1-(2:ℝ)^(-b)
  let P := ((2/d)/6+(6/d^2)/6)
  let C := T+M/b+M*P
  have hd : 0<d := by
    unfold d
    exact sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hb₀))
  have hP : 0<P := by unfold P; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro x y ell τ hx hy hly ha ha₁ hτ
  dsimp only
  let a := smoothSaddle x y
  let V := smoothPerronRealVariance y a
  let c := min (2/π^2/(1+d⁻¹^2)) (1/2)
  let z := smoothPerronLine a τ
  let L := smoothMellinMoment ell 0 (a:ℂ)+(a:ℂ)*smoothMellinMoment ell 1 (a:ℂ)
  let Q := (1+|ell|)^(ε-a)
  let E := exp (-c*V*τ^2)
  let X := smoothPerronSignedKernel x y τ
  let G : ℂ := ((exp (-(V*τ^2/2)):ℝ):ℂ)
  let F := smoothMellinWave ell z-smoothMellinWave ell (a:ℂ)
  let J := (τ:ℂ)*Complex.I*L
  have hE : 0<E := exp_pos _
  have hV : 0≤V := by unfold V smoothPerronRealVariance; exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hY : 0≤log y := (zero_le_one' ℝ).trans hly
  have hQ : 0≤Q := by unfold Q; positivity
  have hτ₁ : |τ|≤1 := by
    have h := mul_le_mul_of_nonneg_left hly (abs_nonneg τ)
    linarith
  have hF : ‖F-J‖≤T*Q*τ^2 := by
    refine (le_of_eq ?_).trans (hTaylor ell a τ ha ha₁ hτ₁)
    congr 1
    unfold F J
    ring
  have hL : ‖L‖≤M*Q := (hPhi ell (a:ℂ) (by simpa only [Complex.ofReal_re])
    (by simpa only [Complex.ofReal_re]) (by simp)).2.1
  have hJ : ‖J‖≤|τ| *(M*Q) := by
    unfold J
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hL (abs_nonneg τ)
  have hKernel := smoothPerronSignedKernel_gaussian_error hx hy hb₀ ha τ hτ
  have hX : ‖X‖≤E := hKernel.1
  let R := (2/d)*(log y)*V*|τ|^3/6+((6/d^2)*(log y)^2*V)*|τ|^4/6+|τ|/b
  have hXG : ‖X-G‖≤E*R := hKernel.2
  have hsmall : R*|τ|≤P*(log y)*V*τ^4+τ^2/b := by
    have h₀ : (log y)^2*V*|τ|^5≤(log y)*V*|τ|^4 := by
      have h := mul_le_mul_of_nonneg_right hτ (show 0≤(log y)*V*|τ|^4 by positivity)
      nlinarith only [h]
    calc
      _ = ((2/d)/6)*(log y)*V*|τ|^4+((6/d^2)/6)*((log y)^2*V*|τ|^5)+|τ|^2/b := by
        unfold R
        ring
      _ ≤ ((2/d)/6)*(log y)*V*|τ|^4+((6/d^2)/6)*((log y)*V*|τ|^4)+|τ|^2/b :=
        add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left h₀ (by positivity)) _) _
      _ = _ := by
        rw [sq_abs,show |τ|^4=τ^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,← pow_mul]]
        unfold P
        ring
  have hLHS : X*F-G*J = X*(F-J)+(X-G)*J := by ring
  change ‖X*F-G*J‖≤C*Q*E*(τ^2+log y*V*τ^4)
  rw [hLHS]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hR : 0≤R := by unfold R; positivity
  have P1 := mul_le_mul hX hF (norm_nonneg _) hE.le
  have P2 := mul_le_mul hXG hJ (norm_nonneg _) (mul_nonneg hE.le hR)
  calc
    _ ≤ E*(T*Q*τ^2)+(E*R)*(|τ| *(M*Q)) := add_le_add P1 P2
    _ = E*(T*Q*τ^2)+(E*(M*Q))*(R*|τ|) := by ring
    _ ≤ E*(T*Q*τ^2)+(E*(M*Q))*(P*(log y)*V*τ^4+τ^2/b) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hsmall (by positivity)) _
    _ ≤ _ := by
      unfold C
      apply sub_nonneg.mp
      rw [show (T+M/b+M*P)*Q*E*(τ^2+log y*V*τ^4) -
        (E*(T*Q*τ^2)+(E*(M*Q))*(P*log y*V*τ^4+τ^2/b)) =
        (E*Q*(M*P))*τ^2+(E*Q*(T+M/b))*(log y*V*τ^4) by ring]
      positivity

end
end Patience.Sharp
