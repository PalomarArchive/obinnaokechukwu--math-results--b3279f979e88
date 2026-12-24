module
public import Patience.ButsonMinorMomentTuranNorlund
public import Patience.ButsonMinorMomentTuranNewton

/-! Coefficient bounds following Sós–Turán (1955), (8.3)–(8.5). -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset Metric Polynomial
noncomputable section

/-- Actual bound (8.4) when the circle separation supplies a lower
bound for the combined interior and divided-difference denominator. -/
theorem source_turan_divided_difference_bound {ι κ : Type*} [DecidableEq ι]
    [DecidableEq κ] {S : Finset ι} {v : ι → ℂ} (hS : S.Nonempty)
    (hInj : Set.InjOn v S) {r : ℝ} (hr : 0 < r)
    (hn : ∀ i∈S, r < ‖v i‖ ∧ ‖v i‖ ≤ 1)
    (A : Finset κ) (u : κ → ℂ) (hu : ∀ j∈A, ‖u j‖ < r) (m : ℕ)
    {D : ℝ} (hD : 0 < D)
    (hsep : ∀ w : ℂ, ‖w‖=r →
      D ≤ (∏ j∈A, ‖w-u j‖)*(∏ i∈S, ‖w-v i‖)) :
    ‖∑ i∈S, Lagrange.nodalWeight S v i*sourceTuranExterior A u m (v i)‖ ≤
      (r^m*D)⁻¹ := by
  let F (w : ℂ) := sourceTuranExterior A u m w / (∏ i∈S, (w-v i))
  let C : ℝ := (r^(m+1)*D)⁻¹
  let c : ℂ := 2*↑Real.pi*I
  have hcn : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hbound (w : ℂ) (hw : w ∈ sphere (0:ℂ) r) : ‖F w‖ ≤ C := by
    have hnorm : ‖w‖=r := by simpa [mem_sphere,dist_zero_right] using hw
    have h1 : r^(m+1)*D ≤
        (r^(m+1)*(∏ j∈A, ‖w-u j‖))*(∏ i∈S, ‖w-v i‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsep w hnorm) (pow_nonneg hr.le _)
    have h2 := inv_anti₀ (mul_pos (pow_pos hr _) hD) h1
    simp only [F,C,sourceTuranExterior,norm_div,norm_inv,norm_mul,norm_pow,norm_prod,hnorm]
    rw [div_eq_mul_inv, ← one_div, ← one_div, one_div_mul_one_div, one_div]
    exact h2
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hbound
  change ‖c⁻¹ * (∮ w in C(0,r), F w)‖ ≤ r*C at h
  have hN := source_turan_norlund hS hInj hr hn A u hu m
  change (∮ w in C(0,r), F w) =
    -c*(∑ i∈S, Lagrange.nodalWeight S v i*sourceTuranExterior A u m (v i)) at hN
  rw [hN, ← mul_assoc, mul_neg, inv_mul_cancel₀ hcn, neg_one_mul, norm_neg] at h
  have hC : r*C = (r^m*D)⁻¹ := by
    dsimp [C]
    rw [pow_succ]
    field_simp
  exact h.trans_eq hC

/-- Truncated coefficient mass, sufficient since the actual test
polynomial has degree less than the number of listed roots. -/
def sourceTuranCoeffMass (N : ℕ) (P : ℂ[X]) : ℝ :=
  ∑ j∈range N, ‖P.coeff j‖

private theorem source_turan_coeff_mul_linear (N : ℕ) (P : ℂ[X]) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    sourceTuranCoeffMass N ((X-C z)*P) ≤ 2*sourceTuranCoeffMass N P := by
  have hX : sourceTuranCoeffMass N (X*P) ≤ sourceTuranCoeffMass N P := by
    cases N with
    | zero => simp [sourceTuranCoeffMass]
    | succ N =>
      rw [sourceTuranCoeffMass,Finset.sum_range_succ',sourceTuranCoeffMass,Finset.sum_range_succ]
      simp only [coeff_X_mul, coeff_X_mul_zero, norm_zero,add_zero]
      exact le_add_of_nonneg_right (norm_nonneg _)
  unfold sourceTuranCoeffMass at *
  calc
    ∑ j∈range N, ‖((X-C z)*P).coeff j‖ ≤
        ∑ j∈range N, (‖(X*P).coeff j‖+‖z‖*‖P.coeff j‖) := by
      apply sum_le_sum
      intro j _
      rw [sub_mul,coeff_sub,← norm_mul,← coeff_C_mul]
      exact norm_sub_le _ _
    _ = (∑ j∈range N, ‖(X*P).coeff j‖)+‖z‖*(∑ j∈range N, ‖P.coeff j‖) := by
      rw [sum_add_distrib,mul_sum]
    _ ≤ 2*(∑ j∈range N, ‖P.coeff j‖) := by
      have hNN : 0 ≤ ∑ j∈range N, ‖P.coeff j‖ := sum_nonneg (fun j _ => norm_nonneg _)
      have hh := mul_le_mul_of_nonneg_right hz hNN
      linarith

/-- Multiplying by the source nodal polynomial costs at most one
factor of two per normalized node, including repeated values. -/
theorem source_turan_coeff_mul_nodal {ι : Type*} [DecidableEq ι] (N : ℕ)
    (A : Finset ι) (u : ι → ℂ) (hu : ∀ j∈A, ‖u j‖≤1) (P : ℂ[X]) :
    sourceTuranCoeffMass N (Lagrange.nodal A u*P) ≤
      (2:ℝ)^A.card * sourceTuranCoeffMass N P := by
  induction A using Finset.induction_on with
  | empty => simp [Lagrange.nodal_empty]
  | insert j A hj ih =>
    rw [Lagrange.nodal_insert_eq_nodal hj, mul_assoc, card_insert_of_notMem hj, pow_succ,mul_comm _ 2,
      mul_assoc]
    refine (source_turan_coeff_mul_linear N _ (hu j (mem_insert_self j A))).trans ?_
    exact mul_le_mul_of_nonneg_left (ih (fun i hi => hu i (mem_insert_of_mem hi))) (by norm_num)

private theorem source_turan_coeff_C (N : ℕ) (c : ℂ) :
    sourceTuranCoeffMass N (C c) ≤ ‖c‖ := by
  unfold sourceTuranCoeffMass
  cases N with
  | zero => simpa only [range_zero,sum_empty] using norm_nonneg c
  | succ N =>
    rw [sum_range_succ']
    simp only [coeff_C_succ, norm_zero, sum_const_zero, coeff_C_zero, zero_add, le_refl]

/-- Coefficient mass of the actual interpolating product in (8.6).
The bound treats every Newton coefficient using its own separating
contour denominator included in the supplied common bound. -/
theorem source_turan_test_polynomial_mass {κ : Type*} [DecidableEq κ]
    (N : ℕ) {l : ℕ} (v : ℕ → ℂ) (hInj : Set.InjOn v (range l : Finset ℕ))
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hn : ∀ j < l, r < ‖v j‖ ∧ ‖v j‖ ≤ 1)
    (A : Finset κ) (u : κ → ℂ) (hu : ∀ j∈A, ‖u j‖<r) (m : ℕ)
    {D : ℝ} (hD : 0 < D)
    (hsep : ∀ k < l, ∀ w : ℂ, ‖w‖=r →
      D ≤ (∏ j∈A, ‖w-u j‖)*(∏ i∈range (k+1), ‖w-v i‖)) :
    sourceTuranCoeffMass N (Lagrange.nodal A u *
      Lagrange.interpolate (range l) v (sourceTuranExterior A u m ∘ v)) ≤
      l*(2:ℝ)^(A.card+l)*(r^m*D)⁻¹ := by
  let E := sourceTuranExterior A u m
  let B (k : ℕ) := ∑ j∈range (k+1), Lagrange.nodalWeight (range (k+1)) v j*E (v j)
  let b := (r^m*D)⁻¹
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb' (k : ℕ) (hk : k < l) : ‖B k‖ ≤ b := by
    exact source_turan_divided_difference_bound
      ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩
      (hInj.mono (coe_subset.mpr (range_mono (by omega))))
      hr (fun j hj => hn j (by have := mem_range.mp hj; omega))
      A u hu m hD (hsep k hk)
  let T (k : ℕ) := C (B k)*Lagrange.nodal (range k) v
  have hT (k : ℕ) (hk : k < l) :
      sourceTuranCoeffMass N (T k) ≤ (2:ℝ)^l*b := by
    have hk' : (2:ℝ)^k ≤ 2^l := pow_le_pow_right₀ (by norm_num) hk.le
    calc
      _ ≤ (2:ℝ)^k*sourceTuranCoeffMass N (C (B k)) := by
        change sourceTuranCoeffMass N (C (B k)*Lagrange.nodal (range k) v) ≤ _
        rw [mul_comm]
        simpa only [card_range] using source_turan_coeff_mul_nodal N (range k) v
          (fun j hj => (hn j ((mem_range.mp hj).trans hk)).2) (C (B k))
      _ ≤ _ := mul_le_mul hk' ((source_turan_coeff_C N (B k)).trans (hb' k hk))
        (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
  have hsum : sourceTuranCoeffMass N (∑ k∈range l, T k) ≤ (l:ℝ)*2^l*b := by
    calc
      _ ≤ ∑ k∈range l, sourceTuranCoeffMass N (T k) := by
        simp only [sourceTuranCoeffMass,finsetSum_coeff]
        rw [sum_comm]
        exact sum_le_sum (fun j _ => norm_sum_le _ _)
      _ ≤ ∑ _k∈range l, (2:ℝ)^l*b := sum_le_sum (fun k hk => hT k (mem_range.mp hk))
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; ring
  have hpoly : Lagrange.interpolate (range l) v (E ∘ v) = ∑ k∈range l, T k :=
    source_turan_newton_polynomial v hInj E
  change sourceTuranCoeffMass N (Lagrange.nodal A u *
    Lagrange.interpolate (range l) v (E ∘ v)) ≤ l*(2:ℝ)^(A.card+l)*b
  rw [hpoly,pow_add]
  calc
    _ ≤ (2:ℝ)^A.card * sourceTuranCoeffMass N (∑ k∈range l, T k) :=
      source_turan_coeff_mul_nodal N A u (fun j hj => (hu j hj).le.trans hr1) _
    _ ≤ (2:ℝ)^A.card * (l*2^l*b) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end
end Patience.Sharp
end
