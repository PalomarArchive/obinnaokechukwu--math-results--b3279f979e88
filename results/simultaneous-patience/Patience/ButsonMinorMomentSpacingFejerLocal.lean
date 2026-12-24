module
public import Patience.ButsonMinorMomentSpacingFejer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Positivity and central mass of the finite Fourier smoothing kernel. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- A low-frequency character has real part at least one half on the central neighborhood. -/
theorem momentFourier_real_lower (N : ℕ) (hN : 0<N) (x : UnitAddCircle)
    (hx : ‖x‖≤1/(6*(N:ℝ))) (j : ℕ) (hj : j<N) :
    (1:ℝ)/2 ≤ (AddCircle.fourier (j:ℤ) x).re := by
  let e := AddCircle.equivIoc (1:ℝ) (-(1/2):ℝ) x
  have he : ((e:ℝ):UnitAddCircle)=x := AddCircle.coe_equivIoc
  have he' : |(e:ℝ)| ≤ |(1:ℝ)|/2 := by
    rw [abs_one]
    have h := e.property
    exact abs_le.mpr ⟨h.1.le,by linarith [h.2]⟩
  have hnorm : ‖x‖=|(e:ℝ)| := he ▸ (AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2 he'
  have hNc : (0:ℝ)<N := by exact_mod_cast hN
  have hjc : (j:ℝ)≤N := by exact_mod_cast hj.le
  have hjx : (j:ℝ)*|(e:ℝ)| ≤ 1/6 := by
    calc
      _ ≤ (N:ℝ)*|(e:ℝ)| := mul_le_mul_of_nonneg_right hjc (abs_nonneg _)
      _ ≤ (N:ℝ)*(1/(6*(N:ℝ))) := mul_le_mul_of_nonneg_left (hnorm ▸ hx) hNc.le
      _ = _ := by field_simp
  have harg : |2*π*(j:ℝ)*(e:ℝ)| ≤ π/3 := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤2*π*j)]
    nlinarith [mul_le_mul_of_nonneg_left hjx pi_pos.le]
  rw [←he,AddCircle.fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one, Complex.exp_re]
  have hri : (2 * (π:ℂ) * Complex.I * (j:ℂ) * (e:ℝ)).re=0 := by simp [Complex.mul_re, Complex.mul_im]
  have hii : (2 * (π:ℂ) * Complex.I * (j:ℂ) * (e:ℝ)).im=2*π*j*(e:ℝ) := by simp [Complex.mul_re, Complex.mul_im]
  push_cast
  rw [hri,hii,Real.exp_zero,one_mul]
  calc
    (1:ℝ)/2 = Real.cos (π/3) := Real.cos_pi_div_three.symm
    _ ≤ Real.cos |2*π*(j:ℝ)*(e:ℝ)| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) harg
    _ = _ := Real.cos_abs _

/-- Fejér's kernel is nonnegative and its real part is the squared
Dirichlet norm divided by its number of terms. -/
theorem momentFejer_eq_ofReal (N : ℕ) (x : UnitAddCircle) :
    momentFejer N x = ((‖momentDirichlet N x‖^2/(N:ℝ):ℝ):ℂ) := by
  unfold momentFejer
  change (N:ℂ)⁻¹ * (momentDirichlet N x * (starRingEnd ℂ) (momentDirichlet N x)) = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- A positive constant proportion of the central Fejér height holds
on the full 1/(6N) neighborhood. -/
theorem momentFejer_re_lower {N : ℕ} (hN : 0<N) (x : UnitAddCircle)
    (hx : ‖x‖≤1/(6*(N:ℝ))) :
    (N:ℝ)/4≤(momentFejer N x).re := by
  have hNc : (0:ℝ)<N := by exact_mod_cast hN
  have hRe : (N:ℝ)/2 ≤ (momentDirichlet N x).re := by
    rw [momentDirichlet, Complex.re_sum]
    have hsum := Finset.sum_le_sum (s:=range N) (fun j hj =>
      momentFourier_real_lower N hN x hx j (mem_range.mp hj))
    simpa [div_eq_mul_inv] using hsum
  have hnorm : (N:ℝ)/2 ≤ ‖momentDirichlet N x‖ := hRe.trans (Complex.re_le_norm _)
  rw [momentFejer_eq_ofReal, Complex.ofReal_re, le_div_iff₀ hNc]
  nlinarith [pow_le_pow_left₀ (show 0≤(N:ℝ)/2 by positivity) hnorm 2]

end
end Patience.Sharp
