module
public import Patience.ButsonMajorHarperCutoffSizing
public import Patience.ButsonMajorHarperPrimitivePrefix

/-! # Literal H=2001 numerical specialization of the Harper prefix

The unusually large fixed cutoff only serves to make a short,
positive contour shift sufficient. This is real parameter arithmetic,
independent of all primitivity, density and nonvanishing assertions. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter Set
open scoped Topology
noncomputable section

theorem smoothHarper_cutoff2001_prefix_sizing {κ : ℕ} (hκ : 120000000≤κ)
    {c b E : ℝ} (hc : 80≤c) (hb : 0<b) (hE : 0<E)
    (hκE : 36028000*E≤(κ:ℝ)) :
    ∀ᶠ L : ℝ in atTop,
      let y := L^κ
      let H := 2*L^16012
      let ε := 5*c/(4*Real.log y)
      4≤H ∧ 2≤y ∧ 0<ε ∧ ε≤1/2 ∧
      ∀ (m r : ℕ), 0<r → r≤m → (m:ℝ)≤L^2001 →
        ∀ τ : ℝ, |τ|≤H/2 →
          ∀ u ∈ Icc (y^((1/100):ℝ)) y,
            Real.exp 1≤u ∧ (1:ℝ)≤ε*Real.log u ∧
            ((r:ℝ)*H)^(E/3)≤u^((1/60):ℝ) ∧
            (Real.log (2*u)+(u/H)*(Real.log (2*u))^2+
              (u^((11/12):ℝ)*H^2+u/H)*
                (Real.log (16*((r:ℝ)+1)*(|τ|+H+7)/b))^2) ≤
                2*(u^(1-(9/10:ℝ)*ε)+(u/H)*(Real.log ((m:ℝ)*y*H))^2) ∧
            Real.log (m:ℝ)*Real.log u/Real.log 2≤u^(1-(9/10:ℝ)*ε) := by
  have hκ₀ : 0<κ := by omega
  have hLlog : Tendsto (fun L : ℝ => Real.log (L^κ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_pow_atTop hκ₀.ne')
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 100),
    eventually_ge_atTop ((κ:ℝ)+18014),eventually_ge_atTop (128/b),
    eventually_ge_atTop b,eventually_ge_atTop ((Real.log (2:ℝ))⁻¹),
    hLlog.eventually_ge_atTop (30*c)] with L hL he hκL hbL hLb hL₂ hLogs
  dsimp only at *
  let y := L^κ
  let H := 2*L^16012
  let ε := 5*c/(4*Real.log y)
  have hL₀ : 0<L := by linarith
  have hL₁ : 1≤L := by linarith
  have hyL : L≤y := by
    unfold y
    simpa using pow_le_pow_right₀ hL₁ (show 1≤κ by omega)
  have hy : 2≤y := hL.trans hyL
  have hy₀ : 0<y := by linarith
  have hH : 4≤H := by
    have h := pow_le_pow_right₀ hL₁ (show 1≤16012 by omega)
    rw [pow_one] at h
    unfold H
    linarith
  have hH₀ : 0<H := by linarith
  have hHL : L≤H := by
    have h := pow_le_pow_right₀ hL₁ (show 1≤16012 by omega)
    rw [pow_one] at h
    unfold H
    linarith
  have hyl : 0<Real.log y := by change 30*c≤Real.log y at hLogs; linarith
  have hε : 0<ε := by unfold ε; positivity
  have hεU : (9/10:ℝ)*ε≤1/24 := by
    unfold ε
    rw [← mul_div_assoc (9/10:ℝ) (5*c) (4*log y)]
    apply (div_le_iff₀ (by positivity : 0<4*log y)).mpr
    change 30*c≤Real.log y at hLogs
    linarith
  refine ⟨hH,hy,hε,by linarith,?_⟩
  intro m r hr hrm hmL τ hτ u hu
  have hr₁ : (1:ℝ)≤r := by exact_mod_cast hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hrm' : (r:ℝ)≤m := by exact_mod_cast hrm
  have hm₁ : (1:ℝ)≤m := hr₁.trans hrm'
  have hm₀ := zero_lt_one.trans_le hm₁
  have hu₁ : 1≤u := (one_le_rpow (by linarith) (by norm_num)).trans hu.1
  have hu₀ := zero_lt_one.trans_le hu₁
  have hLogU : Real.log y/100≤Real.log u := by
    have h := log_le_log (by positivity : 0<y^((1/100):ℝ)) hu.1
    rw [log_rpow hy₀] at h
    linarith
  have huE : Real.exp 1≤u := by
    have hYL : 100≤Real.log y := by
      rw [← Real.log_exp 100]
      exact log_le_log (Real.exp_pos _) (he.trans hyL)
    rw [← Real.exp_log hu₀]
    apply Real.exp_le_exp.mpr
    linarith
  have hεU' : 1≤ε*Real.log u := by
    calc
      (1:ℝ) ≤ c/80 := by linarith
      _ = ε*(Real.log y/100) := by unfold ε; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLogU hε.le
  have hq0 : (r:ℝ)*H≤L^18014 := by
    calc
      _ ≤ L^2001*(L*L^16012) := by
        apply mul_le_mul (hrm'.trans hmL) _ hH₀.le (by positivity)
        unfold H
        exact mul_le_mul_of_nonneg_right hL (by positivity)
      _ = _ := by rw [← pow_succ',← pow_add]
  have hq : ((r:ℝ)*H)^(E/3)≤u^((1/60):ℝ) := by
    have hK : (18014:ℝ)*(E/3)≤(κ:ℝ)/6000 := by linarith
    calc
      _ ≤ (L^18014)^(E/3) := rpow_le_rpow (by positivity) hq0 (by positivity)
      _ ≤ L^((κ:ℝ)/6000) := by
        rw [← rpow_natCast,← rpow_mul hL₀.le]
        exact rpow_le_rpow_of_exponent_le hL₁ (by exact_mod_cast hK)
      _ = (y^((1/100):ℝ))^((1/60):ℝ) := by
        unfold y
        rw [← rpow_natCast,← rpow_mul (by positivity : 0≤L^((κ:ℝ))),← rpow_mul hL₀.le]
        congr 1
        ring
      _ ≤ _ := rpow_le_rpow (by positivity) hu.1 (by norm_num)
  let M := Real.log ((m:ℝ)*y*H)
  let U := Real.log (2*u)
  let V := Real.log (16*((r:ℝ)+1)*(|τ|+H+7)/b)
  have hM₀ : 0≤M := log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hm₁ (by linarith)) (by linarith))
  have hU₀ : 0≤U := log_nonneg (by linarith)
  have hV₀ : 0≤V := by
    apply log_nonneg
    apply (le_div_iff₀ hb).mpr
    rw [one_mul]
    have hC : (1:ℝ)≤16*((r:ℝ)+1) := by linarith
    exact (hLb.trans hHL).trans (calc
      H ≤ |τ|+H+7 := by linarith [abs_nonneg τ]
      _ ≤ _ := by conv_lhs => rw [← one_mul (|τ|+H+7)]
                  exact mul_le_mul_of_nonneg_right hC (by positivity))
  have hUM : U≤M := by
    apply log_le_log (by positivity)
    calc
      _ ≤ 2*y := mul_le_mul_of_nonneg_left hu.2 (by norm_num)
      _ ≤ _ := by
        have hMH : 2≤(m:ℝ)*H := (by linarith : (2:ℝ)≤H).trans
          (by simpa using mul_le_mul_of_nonneg_right hm₁ hH₀.le)
        calc
          2*y ≤ ((m:ℝ)*H)*y := mul_le_mul_of_nonneg_right hMH hy₀.le
          _ = _ := by ring
  have hVM : V≤M := by
    apply log_le_log (by positivity)
    apply (div_le_iff₀ hb).mpr
    have hr₂ : (r:ℝ)+1≤2*m := by linarith
    have hH' : |τ|+H+7≤4*H := by linarith
    have hs := mul_le_mul (mul_le_mul_of_nonneg_left hr₂ (by norm_num : (0:ℝ)≤16)) hH'
      (show 0≤|τ|+H+7 by positivity) (by positivity : 0≤16*(2*(m:ℝ)))
    have hyb : 128≤y*b := (div_le_iff₀ hb).mp (hbL.trans hyL)
    have hh := mul_le_mul_of_nonneg_right hyb (show 0≤(m:ℝ)*H by positivity)
    nlinarith only [hs,hh]
  have hML : M≤L^2 := by
    have hml := log_le_log hm₀ hmL
    have h₂ := log_le_log (by norm_num : (0:ℝ)<2) hL
    rw [log_pow] at hml
    unfold M H y
    rw [log_mul (mul_pos hm₀ (pow_pos hL₀ _)).ne' (by positivity : 0<2*L^16012).ne',
      log_mul hm₀.ne' (pow_pos hL₀ _).ne',
      log_mul (by norm_num : (2:ℝ)≠0) (pow_pos hL₀ _).ne',log_pow,log_pow]
    have hLL : Real.log L≤L := (Real.log_le_sub_one_of_pos hL₀).trans (by linarith)
    have hp := mul_le_mul hκL hLL (log_nonneg hL₁) hL₀.le
    norm_num at hml ⊢
    nlinarith only [hml,h₂,hp]
  have hCut := smoothHarper_short_positive_cutoff_absorbs_left
    (κ:=κ) (by omega) hL₁ hu.1 hεU
  have hHBound : H^2*V^2≤(L^16012)^2*L^6 := by
    have hV' : V≤L^2 := hVM.trans hML
    have hSq : V^2≤(L^2)^2 := pow_le_pow_left₀ hV₀ hV' _
    have hLsq : 4≤L^2 := by nlinarith
    unfold H
    calc
      _ ≤ (2*L^16012)^2*(L^2)^2 := mul_le_mul_of_nonneg_left hSq (sq_nonneg _)
      _ = (L^16012)^2*(4*L^4) := by ring
      _ ≤ (L^16012)^2*L^6 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        have hh := mul_le_mul_of_nonneg_right hLsq (show 0≤L^4 by positivity)
        nlinarith only [hh]
  have hP : u^((11/12):ℝ)*(H^2*V^2)≤u^(1-(9/10:ℝ)*ε) :=
    (mul_le_mul_of_nonneg_left hHBound (by positivity)).trans (by convert hCut using 1; ring)
  have hLV : L^5≤u^(1-(9/10:ℝ)*ε) := by
    calc
      _ ≤ L^6 := pow_le_pow_right₀ hL₁ (by norm_num)
      _ ≤ u^((11/12):ℝ)*(L^16012)^2*L^6 := by
        conv_lhs => rw [← one_mul (L^6)]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact one_le_mul_of_one_le_of_one_le (one_le_rpow hu₁ (by norm_num))
          (one_le_pow₀ (one_le_pow₀ hL₁))
      _ ≤ _ := hCut
  have hUL : U≤u^(1-(9/10:ℝ)*ε) := (hUM.trans hML).trans
    ((pow_le_pow_right₀ hL₁ (show 2≤5 by norm_num)).trans hLV)
  have hPlainM : Real.log (m:ℝ)≤M := by
    apply log_le_log hm₀
    have hh := one_le_mul_of_one_le_of_one_le (show 1≤y by linarith) (show 1≤H by linarith)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hh hm₀.le
  have hPlainU : Real.log u≤U := log_le_log hu₀ (by linarith)
  have hPlain : Real.log (m:ℝ)*Real.log u/Real.log 2≤L^5 := by
    rw [div_eq_mul_inv]
    have hh := mul_le_mul (hPlainM.trans hML) (hPlainU.trans (hUM.trans hML))
      (Real.log_nonneg hu₁) (by positivity : 0≤L^2)
    have hhh := mul_le_mul hh hL₂ (inv_nonneg.mpr (log_nonneg (by norm_num : (1:ℝ)≤2)))
      (by positivity : 0≤L^2*L^2)
    nlinarith only [hhh]
  have huH : 0≤u/H := by positivity
  have hUM' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU₀ hUM 2) huH
  have hVM' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV₀ hVM 2) huH
  refine ⟨huE,hεU',hq,?_,hPlain.trans hLV⟩
  change U+(u/H)*U^2+(u^((11/12):ℝ)*H^2+u/H)*V^2≤2*(u^(1-(9/10:ℝ)*ε)+(u/H)*M^2)
  nlinarith only [hUL,hUM',hP,hVM']

end
end Patience.Sharp
