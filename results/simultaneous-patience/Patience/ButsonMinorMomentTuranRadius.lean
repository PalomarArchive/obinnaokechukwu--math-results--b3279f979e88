module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! The Chebyshev contour-radius lemma in Sós–Turán (1955), §6.
It is a published ingredient in the shifted power-sum proof. -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset Polynomial Set
noncomputable section

private theorem source_monic_eval_max {P : ℝ[X]} (hP : P.Monic) {n : ℕ}
    (hn : 0<n) (hDeg : P.natDegree=n) :
    ∃ x ∈ Icc (-1:ℝ) 1, ((2:ℝ)^(n-1))⁻¹≤|P.eval x| := by
  obtain ⟨x,hx,hMax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1:ℝ)≤1)) P.continuous.abs.continuousOn
  refine ⟨x,hx,?_⟩
  let M := |P.eval x|
  have hM : 0<M := by
    by_contra! h
    have h1 := Polynomial.Chebyshev.leadingCoeff_le_of_forall_abs_le_one
      (n:=n) (P:=C ((2:ℝ)^n)*P)
      (by rw [degree_C_mul (by positivity),degree_eq_natDegree hP.ne_zero,hDeg])
      (by
        intro y hy
        have hle : |P.eval y|≤M := hMax hy
        have hy0 : P.eval y=0 := abs_eq_zero.mp (le_antisymm (hle.trans h) (abs_nonneg _))
        simp [hy0])
    rw [leadingCoeff_mul_monic hP,leadingCoeff_C] at h1
    exact (not_le_of_gt (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) (by omega))) h1
  have h1 := Polynomial.Chebyshev.leadingCoeff_le_of_forall_abs_le_one
    (n:=n) (P:=C M⁻¹*P)
    (by rw [degree_C_mul (inv_ne_zero hM.ne'),degree_eq_natDegree hP.ne_zero,hDeg])
    (by
      intro y hy
      simp only [eval_mul,eval_C,abs_mul,abs_inv,abs_of_pos hM]
      exact (inv_mul_le_iff₀ hM).2 (by simpa using hMax hy))
  rw [leadingCoeff_mul_monic hP,leadingCoeff_C] at h1
  exact inv_anti₀ (inv_pos.mpr hM) h1 |>.trans_eq (inv_inv M)

/-- A circle wholly separated from the original complex roots with
the monic Chebyshev product lower bound, including repeated roots. -/
theorem source_sos_turan_radius {n : ℕ} (hn : 0<n) (z : Fin n → ℂ) {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) :
    ∃ r ∈ Icc δ 1, ∀ w : ℂ, ‖w‖=r →
      2*((1-δ)/4)^n ≤ ∏ i, ‖w-z i‖ := by
  let a : ℝ := (1-δ)/2
  let b : ℝ := (1+δ)/2
  let x0 (i : Fin n) := (‖z i‖-b)/a
  let P : ℝ[X] := ∏ i, (X-C (x0 i))
  have ha : 0<a := by dsimp [a]; linarith
  have hMon : P.Monic := Polynomial.monic_prod_X_sub_C x0 univ
  have hDeg : P.natDegree=n := by
    dsimp [P]
    rw [Polynomial.natDegree_prod_of_monic _ _
      (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp
  obtain ⟨x,hx,hxB⟩ := source_monic_eval_max hMon hn hDeg
  let r := b+a*x
  refine ⟨r,⟨by dsimp [r,a,b]; nlinarith [hx.1],by dsimp [r,a,b]; nlinarith [hx.2]⟩,?_⟩
  intro w hw
  have hProd : a^n*|P.eval x|=∏ i, |r-‖z i‖| := by
    simp only [P,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
      Finset.abs_prod]
    have hp : (∏ _i : Fin n, a)=a^n := by simp
    rw [← hp,← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [← abs_of_pos ha,← abs_mul]
    congr 1
    dsimp [r,x0]
    field_simp; ring
  have hBound : 2*((1-δ)/4)^n≤a^n*|P.eval x| := by
    have he : 2*((1-δ)/4)^n=a^n*((2:ℝ)^(n-1))⁻¹ := by
      cases n with
      | zero => omega
      | succ n =>
        simp only [Nat.add_sub_cancel]
        rw [show (1-δ)/4=a/2 by dsimp [a]; ring,div_pow,pow_succ (2:ℝ)]
        field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left hxB (by positivity)
  rw [hProd] at hBound
  exact hBound.trans (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i _ => by rw [← hw]; exact abs_norm_sub_norm_le _ _))

/-- The same radius bounds every partial product as in Sós–Turán
(7.3); the lost factors have modulus at most two. -/
theorem source_sos_turan_radius_partial {n : ℕ} (hn : 0<n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖≤1) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ r∈Icc δ 1, ∀ w : ℂ, ‖w‖=r → ∀ S : Finset (Fin n),
      (2*((1-δ)/4)^n)/(2:ℝ)^(n-S.card) ≤ ∏ i∈S, ‖w-z i‖ := by
  obtain ⟨r,hr,h⟩ := source_sos_turan_radius hn z hδ hδ'
  refine ⟨r,hr,?_⟩
  intro w hw S
  have hAll : ∏ i∈(univ\S), ‖w-z i‖ ≤ (2:ℝ)^(n-S.card) := by
    calc
      _ ≤ ∏ _i∈(univ\S), (2:ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        have hTri := norm_sub_le w (z i)
        linarith [hw,hr.2,hz i]
      _ = _ := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ ∏ i, ‖w-z i‖ := h w hw
    _ = (∏ i∈S, ‖w-z i‖)*(∏ i∈(univ\S), ‖w-z i‖) := by
      rw [mul_comm,Finset.prod_sdiff (Finset.subset_univ S)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hAll (Finset.prod_nonneg (fun _ _ => norm_nonneg _))

end
end Patience.Sharp
end
