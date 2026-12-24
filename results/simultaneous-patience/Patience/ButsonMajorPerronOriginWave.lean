module
public import Patience.ButsonMajorPerronMellinWeightedNorm

/-! # True degree-one major-wave bound on the denominator-one arc -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- Unconditional source-scale degree-one wave upper bound at the
zero-centered arc in the fixed-polylog regime. The frequency range
is (1+|delta|xle(log N)^D) and the friability exponent is large
enough to charge the true Perron remainder. No nonprincipal
characters occur for denominator one. -/
theorem smoothCircleWave_polylog_origin_bound {κ D : ℕ} (hκ : 4*(2*D+1)≤κ) (hκ₈ : 8≤κ)
    {d ε : ℝ} (hd : 0<d) (hd₁ : d≤1) (hε : 0<ε) (hε₁ : ε<1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ x δ : ℝ, (N:ℝ)^d≤x → x≤N → 1+|δ| * x≤(log (N:ℝ))^D →
        let y := saddleCutoff κ N
        let a := smoothSaddle x y
        ‖smoothCircleWave ⌊x⌋₊ y δ‖≤
          C*friableCountReal x y*(1+|δ| * x)^(ε-a) := by
  obtain ⟨K,hK,hM⟩ := smoothPerronFullWeightedContour_norm_le hε hε₁
  obtain ⟨B,hB,hE⟩ := smoothPerronFullWeightedContour_polylog_wave_error (A:=2*D) hκ hκ₈ hd hd₁
  obtain ⟨b,hb,hS⟩ := smoothSaddle_polylog_window hκ₈ hd
  let C := 2*K+B
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto (saddleCutoff κ) atTop atTop := by
    have hk : (0:ℝ)<κ := by exact_mod_cast (show 0<κ by omega)
    unfold saddleCutoff
    simpa only [Function.comp_def,rpow_natCast] using (tendsto_rpow_atTop hk).comp hlog
  filter_upwards [hE,hS,hY.eventually_ge_atTop 2,
    (tendsto_log_atTop.comp hY).eventually_ge_atTop 1,hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ),friableCountReal_polylog_comparable hκ₈ hd hd₁]
    with N hE hS hy hly hL hN hΨ x δ hx₁ hx₂ hQ
  let y := saddleCutoff κ N
  let a := smoothSaddle x y
  let W := smoothPerronFullWeightedContour x y a (log y)⁻¹ δ
  let F := friableCountReal x y
  let L := log (N:ℝ)
  let Q := 1+|δ| * x
  have hx : 1<x := (one_lt_rpow (by exact_mod_cast (show 1<N by omega)) hd).trans_le hx₁
  have hx₀ := zero_lt_one.trans hx
  have ha₀ : (1/2:ℝ)≤a := (hS x hx₁ hx₂).1
  have ha : a≤1 := (hS x hx₁ hx₂).2.trans hb.le
  have hF : 0≤F := by unfold F friableCountReal; positivity
  have hQ₁ : 1≤Q := le_add_of_nonneg_right (mul_nonneg (abs_nonneg δ) hx₀.le)
  have hQs : 0<Q := zero_lt_one.trans_le hQ₁
  have hQbound : Q/L^(2*D)≤Q^(ε-a) := by
    have H : Q^2≤L^(2*D) := by
      rw [Nat.mul_comm 2,pow_mul]
      exact pow_le_pow_left₀ hQs.le hQ 2
    calc
      _ ≤ Q/(Q^2) := div_le_div_of_nonneg_left hQs.le (pow_pos hQs _) H
      _ = Q^(-(1:ℝ)) := by rw [rpow_neg_one]; field_simp
      _ ≤ _ := rpow_le_rpow_of_exponent_le hQ₁ (by linarith)
  have hW := hM x y δ hx hy hly ha₀ ha
  rw [abs_mul,abs_of_pos hx₀] at hW
  have hW' : ‖W‖≤2*K*F*Q^(ε-a) := by
    refine hW.trans ?_
    calc
      _ ≤ (K*(2*F))*Q^(ε-a) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hΨ x hx₁ hx₂).2 hK.le) (rpow_nonneg hQs.le _)
      _ = _ := by ring
  have hR := hE x δ hx₁ hx₂
  have hR' : ‖smoothCircleWave ⌊x⌋₊ y δ-W‖≤B*F*Q^(ε-a) := by
    refine hR.trans ?_
    change B*Q*F/L^(2*D)≤_
    rw [show B*Q*F/L^(2*D)=B*F*(Q/L^(2*D)) by ring]
    exact mul_le_mul_of_nonneg_left hQbound (by positivity)
  change ‖smoothCircleWave ⌊x⌋₊ y δ‖≤C*F*Q^(ε-a)
  calc
    _ ≤ ‖smoothCircleWave ⌊x⌋₊ y δ-W‖+‖W‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := (add_le_add hR' hW').trans_eq (by unfold C; ring)

end
end Patience.Sharp
