module

public import Shellsort.LogIntegration

@[expose] public section

/-! # The exact inversion bound (Theorem 2)
For each pass we integrate only on its own nonnegative activation window.
No monotonicity or distinctness of the gaps is required.
-/

open Real Set Finset
namespace Shellsort

/-- Both inequalities of (1), with the actual ordered-prefix maxima and the
stated constant. The result holds for any member g satisfying 2g ≤ n, hence
also for the minimum gap. -/
theorem inversion_bound {n g : ℕ} (H : List ℕ) (hp : ∀ h ∈ H, 0 < h)
    (hg : g ∈ H) (hng : 2*g ≤ n) :
    (log ((n:ℝ)/g))^2-(log 2)^2 ≤
      ∑ j : Fin H.length, ((log (2+256*(charge n H j:ℝ)/n))^2-(log 2)^2) ∧
    (∑ j : Fin H.length, ((log (2+256*(charge n H j:ℝ)/n))^2-(log 2)^2)) ≤
      256/(n:ℝ)*∑ j : Fin H.length, (charge n H j:ℝ) := by
  classical
  let z (j : Fin H.length) : ℝ := H.get j
  let r (j : Fin H.length) : ℝ := 2+256*(charge n H j:ℝ)/n
  have hgp : 0 < (g:ℝ) := by exact_mod_cast hp _ hg
  have hn' : 2*(g:ℝ) ≤ n := by exact_mod_cast hng
  have hnp : 0 < (n:ℝ) := by linarith
  have hzp (j) : 0 < z j := by dsimp [z]; exact_mod_cast hp _ (List.get_mem H j)
  have hr (j) : 2 ≤ r j := by dsimp [r]; apply le_add_of_nonneg_right; positivity
  have hrp (j) : 0 < r j := by linarith [hr j]
  let c := fun j => log (z j)
  let l := fun j => log (2*z j)
  let u := fun j => log (r j*z j)
  have hcl (j) : c j ≤ l j := Real.log_le_log (hzp j) (by linarith [hzp j])
  have hlu (j) : l j ≤ u j := Real.log_le_log (mul_pos (by norm_num) (hzp j)) (mul_le_mul_of_nonneg_right (hr j) (hzp j).le)
  have hab := Real.log_le_log (show 0 < 2*(g:ℝ) by positivity) hn'
  have hc (x) (hx : x ∈ Icc (log (2*(g:ℝ))) (log n)) :
      2*(x-log g) ≤ ∑ j, (Icc (l j) (u j)).indicator (fun y => 2*(y-c j)) x := by
    have H' := gap_packing H hp hg (exp x) ((Real.log_le_iff_le_exp (by positivity)).1 hx.1)
      ((Real.le_log_iff_exp_le hnp).1 hx.2)
    have hv (j : Fin H.length) : 0 < exp x / (H.get j:ℝ) := div_pos (exp_pos _) (hzp j)
    have HH := Real.log_le_log (div_pos (exp_pos _) hgp) H'
    rw [Real.log_prod (fun j _ => (hv j).ne'), Real.log_div (exp_pos _).ne' hgp.ne',Real.log_exp] at HH
    have eq₁ : (∑ j ∈ active n H (exp x), log (exp x / (H.get j:ℝ))) =
        ∑ j ∈ active n H (exp x), (x-c j) := by
      apply sum_congr rfl; intro j _
      rw [Real.log_div (exp_pos _).ne' (hzp j).ne',Real.log_exp]
    rw [eq₁] at HH
    calc
      _ ≤ 2 * ∑ j ∈ active n H (exp x), (x-c j) := by linarith
      _ = _ := by
        rw [mul_sum]; unfold active; rw [sum_filter]
        apply sum_congr rfl; intro j _
        have he : (2*(H.get j:ℝ) ≤ exp x ∧ exp x ≤ (2+256*(charge n H j:ℝ)/n)*(H.get j:ℝ)) ↔
          x ∈ Icc (l j) (u j) := by
          exact and_congr (Real.log_le_iff_le_exp (mul_pos (by norm_num) (hzp j))).symm
            (Real.le_log_iff_exp_le (mul_pos (hrp j) (hzp j))).symm
        simp_rw [he, indicator_apply]
  have HH := integrated_windows hab l u c hcl hlu hc
  have eq₂ (j) : u j-c j = log (r j) := by dsimp [u,c]; rw [log_mul (hrp j).ne' (hzp j).ne']; ring
  have eq₃ (j) : l j-c j = log 2 := by dsimp [l,c]; rw [log_mul (by norm_num) (hzp j).ne']; ring
  simp_rw [eq₂,eq₃] at HH
  rw [log_mul (by norm_num) hgp.ne', add_sub_cancel_right] at HH
  constructor
  · rwa [log_div hnp.ne' hgp.ne']
  · rw [mul_sum]
    apply sum_le_sum; intro j _
    have h := log_sq_increment (hr j)
    exact h.trans_eq (by dsimp [r]; ring)

end Shellsort
