module
public import Patience.ButsonMinorPointCharacterWedgePrincipalUpper
public import Patience.ButsonMinorPointCharacterWedgeNonprincipalUpper
public import Patience.ButsonMinorPointCharacterWedgeReflection
public import Patience.ButsonMinorPointCharacterWedgeScalars

/-! # The usual logarithmic zero-free wedge, except real quadratic zeros

Montgomery–Vaughan Theorem 11.3 cases 1–3, sufficient for
the patience character rectangle once its real exceptional zeros
are separately excluded. No assertion of the final signed contour.
-/

@[expose] public section
namespace Patience.Sharp
open Complex Real Finset
open scoped ComplexConjugate
noncomputable section

private def wedgeValue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ t : ℝ) : ℝ :=
  (-(logDeriv χ.LFunction ((σ:ℂ)+(t:ℂ)*I))).re

private theorem wedgeCombination {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1<σ) (t : ℝ) :
    0≤3*wedgeValue (1:DirichletCharacter ℂ q) σ 0+4*wedgeValue χ σ t+wedgeValue (χ^2) σ (2*t) := by
  have h := smoothCharacterWedge_positive χ hσ t
  norm_num [smoothCharacterMangoldtLogDerivative,smoothPerronLine,Complex.add_re,Complex.mul_re,
    neg_div,Complex.neg_re] at h
  unfold wedgeValue
  simp only [logDeriv,Pi.div_apply,Complex.neg_re,ofReal_zero,zero_mul,add_zero]
  push_cast
  linarith

private theorem realPole_eval (σ t : ℝ) :
    ((((σ:ℂ)+(t:ℂ)*I)-1)⁻¹).re=(σ-1)/((σ-1)^2+t^2) := by
  simp only [Complex.inv_re, Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
     Complex.one_re,Complex.one_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
     Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
     mul_one,mul_zero,sub_zero,add_zero,zero_add,pow_two]

private theorem ordinaryCenterOffset (β γ t : ℝ) :
    let c := (3/2:ℂ)+(t:ℂ)*I
    let r := (β:ℂ)+(γ:ℂ)*I
    ‖r-c‖^2=(β-3/2)^2+(γ-t)^2 := by
  dsimp only
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
     Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
     Complex.div_re,Complex.div_im,mul_zero,zero_mul,sub_zero,
     add_zero,zero_add,pow_two]
  norm_num

private theorem ordinaryInv_eval (σ β t γ : ℝ) :
    ((((σ:ℂ)+(t:ℂ)*I)-((β:ℂ)+(γ:ℂ)*I))⁻¹).re=
      (σ-β)/((σ-β)^2+(t-γ)^2) := by
  simp only [Complex.inv_re, Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
    Complex.mul_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,sub_zero,
    add_zero,zero_add,pow_two]

/-- Actual uniform complex L-function wedge. A zero here must be both
real and belonging to an order-two nonprincipal character. The actual
positive real gap is an independent issue. -/
theorem smoothCharacterWedge_nonreal_exclusion :
    ∃ c₀ : ℝ, 0<c₀ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (_hχ : χ≠1)
      (ρ : ℂ), 1-c₀/Real.log ((q:ℝ)*(|ρ.im|+4)) < ρ.re →
        χ.LFunction ρ=0 → χ^2=1 ∧ ρ.im=0 := by
  classical
  obtain ⟨CP,hCP,P⟩ := smoothCharacterWedge_principal_logDeriv_upper
  obtain ⟨CN,hCN,N⟩ := smoothCharacterWedge_nonprincipal_logDeriv_upper
  let C := 5*CP+6*CN
  have hC : 0<C := by unfold C; positivity
  have h4 : 0<Real.log (4:ℝ) := Real.log_pos (by norm_num)
  let c₀ := min (Real.log 4/13) (1/(27*C))
  have hc₀ : 0<c₀ := lt_min (by positivity) (by positivity)
  refine ⟨c₀,hc₀,?_⟩
  intro q _ χ hχ ρ hnear hzero
  let β := ρ.re
  let γ := ρ.im
  let B := (q:ℝ)*(|γ|+4)
  let H := Real.log B
  let d := 1-β
  let E := C*H
  have hq : (1:ℝ)≤q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hB : (4:ℝ)≤B := by
    unfold B
    exact (by linarith [abs_nonneg γ] : (4:ℝ)≤|γ|+4).trans
      (le_mul_of_one_le_left (by positivity) hq)
  have hH4 : Real.log (4:ℝ)≤H := Real.log_le_log (by norm_num) hB
  have hH := h4.trans_le hH4
  have hβU : β<1 := by
    by_contra hn
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (le_of_not_gt hn) hzero
  have hd : 0<d := sub_pos.mpr hβU
  have hdnear : d<c₀/H := by unfold d; linarith [hnear]
  have hd13 : d<1/13 := by
    refine hdnear.trans_le ?_
    apply (div_le_iff₀ hH).mpr
    have hc := min_le_left (Real.log 4/13) (1/(27*C))
    unfold c₀
    linarith
  have hcontr : d*E<1/27 := by
    have h := (mul_lt_mul_of_pos_right hdnear hH)
    rw [div_mul_cancel₀ _ hH.ne'] at h
    have hc := min_le_right (Real.log 4/13) (1/(27*C))
    have hh := mul_lt_mul_of_pos_right (h.trans_le hc) hC
    rw [show (1/(27*C))*C = 1/27 by field_simp] at hh
    unfold E
    convert hh using 1 ; ring
  have hL0 : Real.log ((q:ℝ)*(|0|+4))≤H := by
    apply Real.log_le_log (by positivity)
    simp only [abs_zero,zero_add]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg γ]) (by linarith)
  have hL2 : Real.log ((q:ℝ)*(|2*γ|+4))≤2*H := by
    change Real.log ((q:ℝ)*(|2*γ|+4))≤(2:ℝ)*Real.log B
    rw [← show Real.log (B^2)=(2:ℝ)*Real.log B by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have ht : (q:ℝ)*(2*|γ|+4) ≤ 2*B := by
      have he : 2*|γ|+4≤2*(|γ|+4) := by linarith
      unfold B
      nlinarith [mul_le_mul_of_nonneg_left he (by linarith : (0:ℝ)≤q)]
    exact ht.trans (by nlinarith)
  have hr : ρ=(β:ℂ)+(γ:ℂ)*I := by
    apply Complex.ext <;> simp [β,γ]
  let cγ := (3/2:ℂ)+(γ:ℂ)*I
  let uγ := ρ-cγ
  have huγ : ‖uγ‖≤5/6 := by
    have hh : ‖uγ‖^2=(β-3/2)^2 := by
      unfold uγ cγ
      rw [hr]
      simpa using ordinaryCenterOffset β γ γ
    have hβl : 12/13<β := by unfold d at hd13; linarith
    have ha : |β-3/2|≤5/6 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hab := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs,← hh] at hab
    nlinarith [norm_nonneg uγ]
  have hZγ : χ.LFunction (uγ+cγ)=0 := by simpa [uγ] using hzero
  have hSig6 : 1<1+6*d := by linarith
  have hSig6' : 1+6*d≤2 := by linarith
  have hP0 : wedgeValue (1:DirichletCharacter ℂ q) (1+6*d) 0≤1/(6*d)+CP*H := by
    have hh := P q (1+6*d) 0 hSig6 hSig6'
    unfold wedgeValue
    rw [realPole_eval,show 1+6*d-1=6*d by ring] at hh
    simp only [zero_pow (by norm_num : (2:ℕ)≠0),add_zero] at hh
    have hδ : (6*d)/((6*d)^2)=1/(6*d) := by field_simp
    rw [hδ] at hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hL0 hCP.le))
  have hNγ : wedgeValue χ (1+6*d) γ≤CN*H-1/(7*d) := by
    have hh := N q χ hχ (1+6*d) γ hSig6 hSig6' {uγ}
      (fun w hw => by simpa only [Finset.mem_singleton.mp hw] using (And.intro huγ hZγ))
    unfold wedgeValue
    change _≤_ at hh
    rw [sum_singleton] at hh
    have hδ : (1+6*d)-β=7*d := by unfold d; ring
    have hh' : ((((↑(1+6*d):ℂ)+(γ:ℂ)*I)-(uγ+cγ))⁻¹).re=1/(7*d) := by
      rw [show uγ+cγ=ρ by unfold uγ; ring,hr,ordinaryInv_eval,hδ,sub_self,
        zero_pow (by norm_num : (2:ℕ)≠0),add_zero]
      field_simp
    rw [hh'] at hh
    exact hh
  by_cases h₂ : χ^2=1
  · refine ⟨h₂,?_⟩
    by_contra hγ
    by_cases hfar : 6*d≤|γ|
    · have hPole := P q (1+6*d) (2*γ) hSig6 hSig6'
      rw [realPole_eval,show 1+6*d-1=6*d by ring,show (2*γ)^2=4*γ^2 by ring] at hPole
      have hsum := wedgeCombination χ hSig6 γ
      rw [h₂] at hsum
      have hUpper : wedgeValue (1:DirichletCharacter ℂ q) (1+6*d) (2*γ)≤
          (6*d)/((6*d)^2+4*γ^2)+2*CP*H := by
        have he : CP*Real.log ((q:ℝ)*(|2*γ|+4))≤2*CP*H :=
          (mul_le_mul_of_nonneg_left hL2 hCP.le).trans_eq (by ring)
        exact hPole.trans (add_le_add le_rfl he)
      have h : 0≤3/(6*d)-4/(7*d)+(6*d)/((6*d)^2+4*γ^2)+E := by
        unfold E C
        simp only [div_eq_mul_inv] at hP0 hNγ hUpper ⊢
        nlinarith [mul_nonneg hCN.le hH.le]
      have hc := smoothCharacterWedge_case2_gap hd hfar h
      nlinarith
    · have hnearγ : |γ|≤6*d := le_of_not_ge hfar
      let c0 : ℂ := 3/2
      let u := ρ-c0
      let v := conj ρ-c0
      have huc : u+c0=ρ := by unfold u; ring
      have hvc : v+c0=conj ρ := by unfold v; ring
      have hdiff : u≠v := by
        intro he
        have he' : ρ=conj ρ := by simpa only [huc,hvc] using congrArg (·+c0) he
        have hi := congrArg Complex.im he'
        rw [Complex.conj_im] at hi
        exact hγ (by linarith)
      have hnorm (τ : ℝ) (ht : |τ|≤6*d) :
          ‖(β:ℂ)+(τ:ℂ)*I-c0‖≤5/6 := by
        have hh := ordinaryCenterOffset β τ 0
        simp only [ofReal_zero,zero_mul,add_zero,sub_zero] at hh
        have hβl : 12/13<β := by unfold d at hd13; linarith
        have hA : (β-3/2)^2 ≤ (15/26:ℝ)^2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) 2
        have hB' : τ^2≤(6/13:ℝ)^2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (ht.trans (by linarith)) 2
        change ‖(β:ℂ)+(τ:ℂ)*I-(3/2:ℂ)‖≤_
        nlinarith [norm_nonneg ((β:ℂ)+(τ:ℂ)*I-(3/2:ℂ))]
      have hu : ‖u‖≤5/6 := by unfold u; rw [hr]; exact hnorm _ hnearγ
      have hNegR : conj ρ=(β:ℂ)+(-γ:ℝ)*I := by rw [hr]; simp
      have hv : ‖v‖≤5/6 := by unfold v; rw [hNegR]; exact hnorm _ (by simpa using hnearγ)
      have hSig13 : 1<1+13*d := by linarith
      have hSig13' : 1+13*d≤2 := by linarith
      have hn := N q χ hχ (1+13*d) 0 hSig13 hSig13' {u,v}
        (fun w hw => by
          simp only [mem_insert,mem_singleton] at hw
          simp only [show (3/2:ℂ)+(0:ℝ)*I=c0 by simp [c0]]
          rcases hw with rfl | rfl
          · exact ⟨hu,huc ▸ hzero⟩
          · exact ⟨hv,hvc ▸ smoothCharacterWedge_conj_zero χ hχ h₂ hzero⟩)
      rw [sum_insert (by simpa using hdiff),sum_singleton] at hn
      simp only [ofReal_zero,zero_mul,add_zero] at hn
      have hPole := P q (1+13*d) 0 hSig13 hSig13'
      rw [realPole_eval,show 1+13*d-1=13*d by ring] at hPole
      simp only [zero_pow (by norm_num : (2:ℕ)≠0),add_zero] at hPole
      rw [show (13*d)/(13*d)^2=1/(13*d) by field_simp] at hPole
      rw [huc,hvc,hNegR,hr] at hn
      have hδ : 1+13*d-β=14*d := by unfold d; ring
      have hi₁ := ordinaryInv_eval (1+13*d) β 0 γ
      have hi₂ := ordinaryInv_eval (1+13*d) β 0 (-γ)
      simp only [ofReal_zero,zero_mul,add_zero,hδ,zero_sub,neg_neg,neg_sq] at hi₁ hi₂
      rw [hi₁,hi₂] at hn
      have hsum := wedgeCombination χ hSig13 0
      rw [h₂] at hsum
      simp only [mul_zero] at hsum
      have hM0 : wedgeValue (1:DirichletCharacter ℂ q) (1+13*d) 0 ≤1/(13*d)+CP*H :=
        hPole.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hL0 hCP.le))
      have hM1 : wedgeValue χ (1+13*d) 0≤ CN*H-(28*d)/((14*d)^2+γ^2) := by
        unfold wedgeValue
        simp only [ofReal_zero,zero_mul,add_zero]
        have he := mul_le_mul_of_nonneg_left hL0 hCN.le
        have hh : CN*Real.log ((q:ℝ)*(|0|+4)) -
            ((14*d)/((14*d)^2+γ^2)+(14*d)/((14*d)^2+γ^2)) ≤
                CN*H-(28*d)/((14*d)^2+γ^2) := by
          rw [show (28*d)/((14*d)^2+γ^2) =
              (14*d)/((14*d)^2+γ^2)+(14*d)/((14*d)^2+γ^2) by ring]
          exact sub_le_sub_right he _
        exact hn.trans hh
      have h : 0≤1/(13*d)-(28*d)/((14*d)^2+γ^2)+E := by
        unfold E C
        simp only [div_eq_mul_inv] at hM0 hM1 ⊢
        nlinarith [mul_nonneg hCP.le hH.le,mul_nonneg hCN.le hH.le]
      have hc := smoothCharacterWedge_case3_gap hd hnearγ h
      nlinarith
  · have hN0 := N q (χ^2) h₂ (1+6*d) (2*γ) hSig6 hSig6' ∅ (by simp)
    have hN₂ : wedgeValue (χ^2) (1+6*d) (2*γ)≤2*CN*H := by
      unfold wedgeValue
      simp only [sum_empty,sub_zero] at hN0
      exact hN0.trans ((mul_le_mul_of_nonneg_left hL2 hCN.le).trans_eq (by ring))
    have hsum := wedgeCombination χ hSig6 γ
    have h : 0≤3/(6*d)-4/(7*d)+E := by
      unfold E C
      simp only [div_eq_mul_inv] at hP0 hNγ ⊢
      nlinarith [mul_nonneg hCP.le hH.le]
    have hc := smoothCharacterWedge_case1_gap hd h
    nlinarith

end
end Patience.Sharp
