module
public import Patience.ButsonMajorTZSchwartzKernel

/-! # Exact logarithmic localization and a fixed-character sieve callback

The finite window offset is arbitrary. The original offset is of
order `Q²`; a fixed-character coarse Selberg count can use a larger
polynomial offset absorbed later by the source prime cutoff. -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset
noncomputable section

/-- The exact window condition and size after logarithmic translation.
Its width is `V-U`, not the length of a logarithmic interval. -/
theorem smoothGallagher_log_window {δ x : ℝ} (hδ : 0<δ)
    (hδ' : 4*Real.pi*δ≤1) {n : ℕ} (hn : 0<n) :
    let U := Real.exp (2*Real.pi*(x-δ))
    let V := Real.exp (2*Real.pi*(x+δ))
    0≤U ∧ U≤V ∧
    (|x-Real.log (n:ℝ)/(2*Real.pi)|<δ → U<(n:ℝ) ∧ (n:ℝ)<V) ∧
    (U<(n:ℝ) → V-U≤(8*Real.pi)*δ*(n:ℝ)) := by
  let U := Real.exp (2*Real.pi*(x-δ))
  let V := Real.exp (2*Real.pi*(x+δ))
  have hP : (0:ℝ)<2*Real.pi := by positivity
  have hn₀ : (0:ℝ)<n := by exact_mod_cast hn
  have hU : 0<U := Real.exp_pos _
  have hA : 0≤4*Real.pi*δ := by positivity
  have hUV : U≤V := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith) hP.le
  refine ⟨hU.le,hUV,?_,?_⟩
  · intro h
    obtain ⟨h1,h2⟩ := abs_lt.mp h
    have hL : 2*Real.pi*(x-δ)<Real.log (n:ℝ) := by
      have hh := (lt_div_iff₀ hP).mp (show x-δ<Real.log (n:ℝ)/(2*Real.pi) by linarith)
      simpa only [mul_comm] using hh
    have hH : Real.log (n:ℝ)<2*Real.pi*(x+δ) := by
      have hh := (div_lt_iff₀ hP).mp (show Real.log (n:ℝ)/(2*Real.pi)<x+δ by linarith)
      simpa only [mul_comm] using hh
    exact ⟨(Real.exp_lt_exp.mpr hL).trans_eq (Real.exp_log hn₀),
      (Real.exp_log hn₀).symm.trans_lt (Real.exp_lt_exp.mpr hH)⟩
  · intro hN
    have he : V=U*Real.exp (4*Real.pi*δ) := by
      dsimp [V,U]
      rw [← Real.exp_add]
      congr 1
      ring
    have hB : 0≤Real.exp (4*Real.pi*δ)-1 := by linarith [Real.one_le_exp_iff.mpr hA]
    have hC := Real.abs_exp_sub_one_le (x:=4*Real.pi*δ) (by simpa [abs_of_nonneg hA] using hδ')
    rw [abs_of_nonneg hB,abs_of_nonneg hA] at hC
    change U<(n:ℝ) at hN
    change V-U≤(8*Real.pi)*δ*(n:ℝ)
    rw [he,← mul_sub_one]
    calc
      _ ≤ (n:ℝ)*(Real.exp (4*Real.pi*δ)-1) := mul_le_mul_of_nonneg_right hN.le hB
      _ ≤ _ := (mul_le_mul_of_nonneg_left hC hn₀.le).trans_eq (by ring)

/-- Insert the exact finite-window bound under the localized sum.
The coefficient sequence already contains the desired sieve support. -/
theorem smoothGallagher_window_pointwise {δ : ℝ} (hδ : 0<δ)
    (hδ' : 4*Real.pi*δ≤1) {L A B : ℝ} (hA : 0≤A)
    (S : Finset ℕ) (hS : ∀ n∈S,0<n) (a χ : ℕ→ℂ)
    (hWindow : ∀ U V : ℝ, 0≤U → U≤V → ∀ c : ℕ→ℂ,
      L*‖∑ n∈S.filter (fun (n : ℕ) => U<(n:ℝ) ∧ (n:ℝ)≤V), c n*χ n‖^2≤
        A*(V-U+B)*∑ n∈S.filter (fun (n : ℕ) => U<(n:ℝ) ∧ (n:ℝ)≤V), ‖c n‖^2) (x : ℝ) :
    L*‖smoothGallagherWindow (smoothGallagherKernel δ hδ) S (fun n => a n*χ n) x‖^2≤
      ∑ n∈S, (A*((8*Real.pi)*δ*(n:ℝ)+B)*‖a n‖^2)*
        ‖smoothGallagherKernel δ hδ (x-Real.log (n:ℝ)/(2*Real.pi))‖^2 := by
  let U := Real.exp (2*Real.pi*(x-δ))
  let V := Real.exp (2*Real.pi*(x+δ))
  let F := smoothGallagherKernel δ hδ
  let c (n : ℕ) := a n*F (x-Real.log (n:ℝ)/(2*Real.pi))
  let Sn := S.filter (fun (n : ℕ) => U<(n:ℝ) ∧ (n:ℝ)≤V)
  have hU : 0≤U := (Real.exp_pos _).le
  have hV : U≤V := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hZ (n : ℕ) (hn : n∈S) (hn' : n∉Sn) :
      F (x-Real.log (n:ℝ)/(2*Real.pi))=0 := by
    apply smoothGallagherKernel_zero_of_le_abs hδ
    by_contra! ht
    have hWin := (smoothGallagher_log_window hδ hδ' (hS n hn) (x:=x)).2.2.1 ht
    exact hn' (mem_filter.mpr ⟨hn,hWin.1,hWin.2.le⟩)
  have he : smoothGallagherWindow F S (fun n => a n*χ n) x=∑ n∈Sn,c n*χ n := by
    change (∑ n∈S, (a n*χ n) • F.compSubConstCLM ℂ (Real.log (n:ℝ)/(2*Real.pi))) x=_
    simp only [sum_apply,smul_apply,smul_eq_mul,SchwartzMap.compSubConstCLM_apply]
    rw [← sum_subset (filter_subset _ _) (fun n hn hn' => by rw [hZ n hn hn',mul_zero])]
    apply sum_congr rfl
    intro n _
    unfold c
    ring
  change L*‖smoothGallagherWindow F S (fun n => a n*χ n) x‖^2≤_
  rw [he]
  have hApply := hWindow U V hU hV c
  calc
    _ ≤ A*(V-U+B)*∑ n∈Sn, ‖c n‖^2 := hApply
    _ = ∑ n∈Sn, (A*(V-U+B)*‖a n‖^2)*‖F (x-Real.log (n:ℝ)/(2*Real.pi))‖^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      rw [show ‖c n‖^2=‖a n‖^2*‖F (x-Real.log (n:ℝ)/(2*Real.pi))‖^2 by
        unfold c; rw [norm_mul,mul_pow]]
      ring
    _ ≤ ∑ n∈Sn, (A*((8*Real.pi)*δ*(n:ℝ)+B)*‖a n‖^2)*
        ‖F (x-Real.log (n:ℝ)/(2*Real.pi))‖^2 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hnS,hnU,_⟩ := mem_filter.mp hn
      have hB := (smoothGallagher_log_window hδ hδ' (hS n hnS) (x:=x)).2.2.2 hnU
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_left hB B) hA) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro n hn hn'
      rw [hZ n hn hn',norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero]

end
end Patience.Sharp
