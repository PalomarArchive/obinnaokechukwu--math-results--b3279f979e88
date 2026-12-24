module
public import Patience.ButsonMajorPerronGaussianKernelError

/-! # The exact small-cutoff shift inside a signed saddle integral -/

@[expose] public section
namespace Patience.Sharp
open Real Finset
noncomputable section

/-- A log-scale change in the real cutoff gives the literal
imaginary exponential multiplier on the same saddle line.
Its odd linear term is separated and the remainder is dominated
by the two genuine even Gaussian moments. -/
theorem smoothPerronScaleKernel_bound {b B : ℝ} (hb : 0<b) (hB : 0<B) :
    ∃ C : ℝ, 0<C ∧ ∀ x y τ ell : ℝ, 1<x → 2≤y → 1≤log y →
      b≤smoothSaddle x y → |τ| * log y≤1 → |ell|≤B*log y →
      let a := smoothSaddle x y
      let V := smoothPerronRealVariance y a
      let d := 1-(2:ℝ)^(-b)
      let c := min (2/π^2/(1+d⁻¹^2)) (1/2)
      ‖smoothPerronSignedKernel x y τ*(Complex.exp ((τ:ℂ)*Complex.I*(ell:ℂ))-1)-
        ((exp (-(V*τ^2/2)):ℝ):ℂ)*((τ:ℂ)*(Complex.I*(ell:ℂ)))‖ ≤
          C*(log y)^2*exp (-c*V*τ^2)*(τ^2+V*τ^4) := by
  let d := 1-(2:ℝ)^(-b)
  let P := ((2/d)/6+(6/d^2)/6)
  let C := B^2*exp B+B/b+B*P
  have hd : 0<d := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hb))
  have hP : 0<P := by unfold P; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro x y τ ell hx hy hly ha hτ he
  dsimp only
  let a := smoothSaddle x y
  let V := smoothPerronRealVariance y a
  let c := min (2/π^2/(1+d⁻¹^2)) (1/2)
  let E := exp (-c*V*τ^2)
  let X := smoothPerronSignedKernel x y τ
  let G : ℂ := ((exp (-(V*τ^2/2)):ℝ):ℂ)
  let L := log y
  let Z := (τ:ℂ)*Complex.I*(ell:ℂ)
  let F := Complex.exp Z-1
  have hV : 0≤V := by unfold V smoothPerronRealVariance; exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hE : 0<E := exp_pos _
  have hL : 0<L := zero_lt_one.trans_le hly
  have hZ : ‖Z‖=|τ| * |ell| := by
    unfold Z
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
  have hZ₁ : ‖Z‖≤B := by
    rw [hZ]
    calc
      _ ≤ |τ| * (B*L) := mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ = B*(|τ| * L) := by ring
      _ ≤ _ := mul_le_of_le_one_right hB.le hτ
  have hZF : ‖F-Z‖≤B^2*exp B*L^2*τ^2 := by
    have hs : (∑ m ∈ Finset.range 2, Z^m/(m.factorial:ℂ))=1+Z := by
      simp [Finset.sum_range_succ]
    have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp Z 2
    rw [hs] at hh
    have heq : F-Z=Complex.exp Z-(1+Z) := by unfold F; ring
    rw [heq]
    refine hh.trans ?_
    have hsq : |ell|^2≤B^2*L^2 := by
      have H := pow_le_pow_left₀ (abs_nonneg ell) he 2
      rwa [mul_pow] at H
    rw [hZ,mul_pow,sq_abs]
    rw [hZ] at hZ₁
    calc
      _ ≤ (τ^2*(B^2*L^2))*exp B := mul_le_mul
        (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) (exp_le_exp.mpr hZ₁)
        (exp_pos _).le (by positivity)
      _ = _ := by ring
  let R := (2/d)*L*V*|τ|^3/6+((6/d^2)*L^2*V)*|τ|^4/6+|τ|/b
  have hK := smoothPerronSignedKernel_gaussian_error hx hy hb ha τ hτ
  have hX : ‖X‖≤E := hK.1
  have hXG : ‖X-G‖≤E*R := hK.2
  have hR : 0≤R := by unfold R; positivity
  have hRτ : R*|τ|≤P*L*V*τ^4+τ^2/b := by
    have h₀ : L^2*V*|τ|^5≤L*V*|τ|^4 := by
      have h := mul_le_mul_of_nonneg_right hτ (show 0≤L*V*|τ|^4 by positivity)
      nlinarith only [h]
    calc
      _ = ((2/d)/6)*L*V*|τ|^4+((6/d^2)/6)*(L^2*V*|τ|^5)+|τ|^2/b := by
        unfold R
        ring
      _ ≤ ((2/d)/6)*L*V*|τ|^4+((6/d^2)/6)*(L*V*|τ|^4)+|τ|^2/b :=
        add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left h₀ (by positivity)) _) _
      _ = _ := by
        rw [sq_abs,show |τ|^4=τ^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,← pow_mul]]
        unfold P
        ring
  have hZ' : ‖Z‖≤|τ| * (B*L) := by
    rw [hZ]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have hL₂ : L≤L^2 := le_self_pow₀ hly (by decide)
  have hLcut : L*(τ^2/b)≤L^2*(τ^2/b) := mul_le_mul_of_nonneg_right hL₂ (by positivity)
  have hErr := mul_le_mul hX hZF (norm_nonneg _) hE.le
  have hErr' := mul_le_mul hXG hZ' (norm_nonneg _) (mul_nonneg hE.le hR)
  change ‖X*F-G*((τ:ℂ)*(Complex.I*(ell:ℂ)))‖≤C*L^2*E*(τ^2+V*τ^4)
  rw [show X*F-G*((τ:ℂ)*(Complex.I*(ell:ℂ)))=X*(F-Z)+(X-G)*Z by unfold Z; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  calc
    _ ≤ E*(B^2*exp B*L^2*τ^2)+(E*R)*(|τ| * (B*L)) := add_le_add hErr hErr'
    _ = E*(B^2*exp B*L^2*τ^2)+(E*(B*L))*(R*|τ|) := by ring
    _ ≤ E*(B^2*exp B*L^2*τ^2)+(E*(B*L))*(P*L*V*τ^4+τ^2/b) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hRτ (by positivity)) _
    _ = E*(B^2*exp B*L^2*τ^2)+E*B*P*L^2*V*τ^4+E*B*(L*(τ^2/b)) := by ring
    _ ≤ E*(B^2*exp B*L^2*τ^2)+E*B*P*L^2*V*τ^4+E*B*(L^2*(τ^2/b)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hLcut (by positivity)) _
    _ ≤ _ := by
      unfold C
      apply sub_nonneg.mp
      rw [show (B^2*exp B+B/b+B*P)*L^2*E*(τ^2+V*τ^4)-
        (E*(B^2*exp B*L^2*τ^2)+E*B*P*L^2*V*τ^4+E*B*(L^2*(τ^2/b))) =
        (E*L^2*B*P)*τ^2+(E*L^2*(B^2*exp B+B/b))*(V*τ^4) by ring]
      positivity

end
end Patience.Sharp
