module
public import Patience.ButsonMajorHarperNormalEnvelope
public import Patience.ButsonMajorHarperNormalGeneralPolylog
public import Patience.ButsonMinorPointCharacterWedgeParameters

/-! # The Harper envelope with an explicit slowly growing strip constant

The same elementary bound as the normal numerical envelope, but the
actual saddle gap `1/(2κ)` gives an explicit width constant
`80+8 log(K(κ+1))`, enabling comparison with the zero-free wedge. -/

@[expose] public section
namespace Patience.Sharp
open Finset Set Filter Real
open scoped Topology Chebyshev
noncomputable section

private theorem harper_explicit_envelope_logs {l : ℝ} (hl : 2≤l) {κ W : ℕ}
    {m r : ℕ} (hm : 0<m) (hr : 0<r) (hrm : r≤m) (hml : (m:ℝ)≤l^W) :
    let H := 2*l^(2*(4*W+2))
    let y := l^κ
    log ((m:ℝ)*y*H)≤((κ:ℝ)+(W:ℝ)+(2*(4*W+2):ℕ)+1)*log l ∧
    log ((r:ℝ)*H)≤((W:ℝ)+(2*(4*W+2):ℕ)+1)*log l ∧
    0≤log (m:ℝ) ∧ log (m:ℝ)≤(W:ℝ)*log l := by
  dsimp only
  have hL : 0<l := by linarith
  have hm₁ : (1:ℝ)≤m := by exact_mod_cast hm
  have hm₀ : (0:ℝ)<m := zero_lt_one.trans_le hm₁
  have hr₀ : (0:ℝ)<r := by exact_mod_cast hr
  have h₂ := log_le_log (show (0:ℝ)<2 by norm_num) hl
  have hml' := log_le_log hm₀ hml
  rw [log_pow] at hml'
  have hrl := (log_le_log hr₀ (by exact_mod_cast hrm : (r:ℝ)≤m)).trans hml'
  rw [log_mul (mul_pos hm₀ (pow_pos hL _)).ne' (mul_pos (by norm_num) (pow_pos hL _)).ne',
    log_mul hm₀.ne' (pow_pos hL _).ne',
    log_mul hr₀.ne' (mul_pos (by norm_num) (pow_pos hL _)).ne',
    log_mul (by norm_num : (2:ℝ)≠0) (pow_pos hL _).ne',log_pow,log_pow]
  exact ⟨by nlinarith only [hml',h₂],by nlinarith only [hrl,h₂],log_nonneg hm₁,hml'⟩

private theorem harper_explicit_saddle_y_power {x y α : ℝ} (hx : 1<x) (hy : 2≤y)
    (hθ : log 2/2*y≤θ y) (ha : α=smoothSaddle x y) :
    y^(1-α)≤(2/log 2)*log x := by
  have hy₀ : 0<y := by linarith
  have hs : 0<α := by rw [ha]; exact (smoothSaddle_spec hx hy).1
  have hh := (div_le_div_of_nonneg_right hθ (rpow_nonneg hy₀.le α)).trans
    (saddlePrimeSum_lower_theta hs hy)
  have he : saddlePrimeSum y α=log x := by rw [ha]; exact (smoothSaddle_spec hx hy).2
  rw [he,mul_div_assoc,← show y^(1-α)=y/y^α by rw [rpow_sub hy₀,rpow_one]] at hh
  have hlog : 0<log (2:ℝ) := log_pos (by norm_num)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hlog).mpr
  nlinarith only [hh]

/-- The numerical source envelope consumes at most a quarter of the
true logarithmic saddle size at an explicit strip width. -/
theorem smoothHarperLemmaOneEnvelope_polylog_explicit {κ W : ℕ} (hκ : 8≤κ)
    {B K : ℝ} (hB : 0<B) (hK : 1≤K) (hKB : 32*B/Real.log 2≤K) :
    let c := 80+8*Real.log (K*((κ:ℝ)+1))
    ∀ᶠ N : ℕ in atTop,
      let L := log (N:ℝ)
      let y := saddleCutoff κ N
      let H := 2*L^(2*(4*W+2))
      let ε := 5*c/(4*log y)
      ∀ x : ℝ, (N:ℝ)^((1:ℝ)/2)≤x → x≤N →
        ∀ m r : ℕ, 0<m → 0<r → r≤m → (m:ℝ)≤L^W →
          ∀ σ ∈ Icc (smoothSaddle x y-c/log y) (smoothSaddle x y),
          B*smoothHarperLemmaOneEnvelope y ε σ H m r≤log x/4 := by
  have hk₀ : 0<κ := by omega
  let Z : ℝ := (W:ℝ)+(2*(4*W+2):ℕ)+1
  have hZ : 0≤Z := by unfold Z; positivity
  let k : ℝ := κ
  have hk : 0<k := by unfold k; exact_mod_cast hk₀
  have h2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have hWin := smoothSaddle_polylog_window_upper_exact hκ (show (0:ℝ)<1/2 by norm_num)
  let d := 1/(2*k)
  have hd : 0<d := by unfold d; positivity
  let A := 2/(log 2*d)
  have hA : 0<A := by positivity
  let c := 80+8*Real.log (K*((κ:ℝ)+1))
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  have hk₁ : (1:ℝ)≤(κ:ℝ)+1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg κ)
  have hKκ : 1≤K*((κ:ℝ)+1) := one_le_mul_of_one_le_of_one_le hK hk₁
  have hc : 0<c := by unfold c; linarith [log_nonneg hKκ]
  let J := 4*(k+Z)
  let S := A*exp c*J^2+(Z+(W:ℝ))*4+1+16*k/(5*c)
  have hS : 0<S := by unfold S J; positivity
  have hmain : B*A*exp (-c/8)≤1/8 := by
    have hden : 0<K*((κ:ℝ)+1) := by positivity
    rw [show -c/8= -10-log (K*((κ:ℝ)+1)) by unfold c; ring,
      exp_sub,exp_log hden]
    have hExp : exp (-10:ℝ)≤1 := exp_le_one_iff.mpr (by norm_num)
    have hM : B*A≤K*((κ:ℝ)+1)/8 := by
      have hBK := mul_le_mul_of_nonneg_right hKB (show 0≤(κ:ℝ) by positivity)
      have hA' : A=4*(κ:ℝ)/log 2 := by unfold A d k; field_simp; ring
      rw [hA']
      ring_nf at hBK ⊢
      nlinarith only [hBK,hK₀.le]
    calc
      _ ≤ B*A*(1/(K*((κ:ℝ)+1))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hExp hden.le) (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hM (by positivity)).trans_eq
        (by field_simp)
  have hL : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto (saddleCutoff κ) atTop atTop :=
    (tendsto_pow_atTop hk₀.ne').comp hL
  have hLarge := (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).eventually_ge_atTop (16*B*S)
  filter_upwards [hWin,hL.eventually_ge_atTop 2,hL.eventually hLarge,
    hY.eventually_ge_atTop 2,hY.eventually saddleTheta_lower_eventually,
    eventually_ge_atTop (2:ℕ)] with N hWin hL₂ hLarge hy hθ hN
  dsimp only
  intro x hxL hxU m r hm hr hrm hml σ hσ
  let L := log (N:ℝ)
  let y := saddleCutoff κ N
  let H := 2*L^(2*(4*W+2))
  let ε := 5*c/(4*log y)
  let α := smoothSaddle x y
  let u := log x
  have hL₀ : 0<L := by linarith
  have hL₁ : 1≤L := by linarith
  have hY₀ : 0<y := by linarith
  have hY₁ : 1≤y := by linarith
  have hYL : 0<log y := log_pos (by linarith)
  have hH : 0<H := by unfold H; positivity
  have hN₁ : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hx : 1<x := (one_lt_rpow hN₁ (show (0:ℝ)<1/2 by norm_num)).trans_le hxL
  have hu : 0<u := log_pos hx
  have huL : u≤L := log_le_log (zero_lt_one.trans hx) hxU
  have hLu : L/2≤u := by
    have H₀ := log_le_log (rpow_pos_of_pos (zero_lt_one.trans hN₁) _) hxL
    rw [log_rpow (zero_lt_one.trans hN₁)] at H₀
    simpa only [u,L,div_eq_mul_inv,mul_comm,one_mul] using H₀
  have hσα : σ≤α := hσ.2
  have hαb : α≤1-d := hWin x hxL hxU
  have hσd : d≤1-σ := by linarith
  have hσ₀ : 0<1-σ := hd.trans_le hσd
  have hYpow := harper_explicit_saddle_y_power hx hy hθ (show α=smoothSaddle x y from rfl)
  have hE₁ : y^(1-σ-(9/10:ℝ)*ε) ≤ y^(1-α)*exp (-c/8) := by
    have he : 1-σ-(9/10:ℝ)*ε≤(1-α)+(-c/8)/log y := by
      dsimp only [ε]
      have hs := hσ.1
      change α-c/log y≤σ at hs
      have h₀ := mul_le_mul_of_nonneg_right hs hYL.le
      field_simp
      field_simp at h₀
      nlinarith only [h₀]
    refine (rpow_le_rpow_of_exponent_le hY₁ he).trans_eq ?_
    rw [rpow_add hY₀,rpow_def_of_pos hY₀ ((-c/8)/log y),mul_div_cancel₀ _ hYL.ne']
  have hE₂ : y^(1-σ)≤y^(1-α)*exp c := by
    have he : 1-σ≤(1-α)+c/log y := by linarith [hσ.1]
    refine (rpow_le_rpow_of_exponent_le hY₁ he).trans_eq ?_
    rw [rpow_add hY₀,rpow_def_of_pos hY₀ (c/log y),mul_div_cancel₀ _ hYL.ne']
  have hTerm₁ : y^(1-σ-(9/10:ℝ)*ε)/(1-σ)≤A*u*exp (-c/8) := by
    refine (div_le_div₀ (by positivity) (hE₁.trans
      (mul_le_mul_of_nonneg_right hYpow (exp_pos _).le)) hd hσd).trans_eq ?_
    unfold A u
    ring
  obtain ⟨hJ,hR,hM₀,hM⟩ := harper_explicit_envelope_logs hL₂ (κ:=κ) (W:=W) hm hr hrm hml
  have hm₁ : (1:ℝ)≤m := by exact_mod_cast hm
  have hLogL : 0≤log L := log_nonneg hL₁
  have hLog : log L≤4*L^((1/4):ℝ) := by
    have h := log_le_rpow_div hL₀.le (show (0:ℝ)<1/4 by norm_num)
    nlinarith only [h]
  have hJ₀ : 0≤log ((m:ℝ)*y*H) := by
    apply log_nonneg
    have hH₁ : 1≤H := by unfold H; have := one_le_pow₀ (n:=2*(4*W+2)) hL₁; linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm₁ hY₁) hH₁
  have hJ₂ : (log ((m:ℝ)*y*H))^2≤J^2*L^((1/2:ℝ)) := by
    have hJ' : log ((m:ℝ)*y*H)≤J*L^((1/4):ℝ) := by
      refine hJ.trans ((mul_le_mul_of_nonneg_left hLog (by positivity)).trans_eq ?_)
      unfold J k Z
      ring
    refine (pow_le_pow_left₀ hJ₀ hJ' 2).trans_eq ?_
    rw [mul_pow,← rpow_mul_natCast hL₀.le]
    norm_num
  have hTerm₂ : y^(1-σ)*(log ((m:ℝ)*y*H))^2/((1-σ)*H)≤
      A*exp c*J^2*L^((1/2:ℝ)) := by
    have hh := hE₂.trans (mul_le_mul_of_nonneg_right hYpow (exp_pos _).le)
    have hh₀ := mul_le_mul hh hJ₂ (sq_nonneg _) (by positivity)
    have hDen := mul_le_mul_of_nonneg_right hσd hH.le
    refine (div_le_div₀ (by positivity) hh₀ (mul_pos hd hH) hDen).trans ?_
    have hU : u≤H := by
      refine huL.trans ?_
      have hT : L^1≤L^(2*(4*W+2)) := pow_le_pow_right₀ hL₁ (by omega)
      unfold H
      rw [pow_one] at hT
      linarith
    change (((2/log 2)*u*exp c)*(J^2*L^((1/2:ℝ))))/(d*H)≤_
    rw [show (((2/log 2)*u*exp c)*(J^2*L^((1/2:ℝ))))/(d*H) =
      (A*exp c*J^2*L^((1/2:ℝ)))*(u/H) by unfold A; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hH).mpr hU)
  have hHalf : L^((1/4):ℝ)≤L^((1/2):ℝ) :=
    rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
  have hHalf₁ : 1≤L^((1/2):ℝ) := one_le_rpow hL₁ (by norm_num)
  have hM₁ : (log (m:ℝ))^((9/10):ℝ)≤1+log (m:ℝ) := by
    by_cases h : 1≤log (m:ℝ)
    · exact (rpow_le_self_of_one_le h (by norm_num)).trans (le_add_of_nonneg_left zero_le_one)
    · exact (rpow_le_one hM₀ (le_of_not_ge h) (by norm_num)).trans
        (le_add_of_nonneg_right hM₀)
  have hε : 1/ε≤(16*k/(5*c))*L^((1/2):ℝ) := by
    have he : 1/ε=(4*k/(5*c))*log L := by
      unfold ε y saddleCutoff k L
      rw [log_pow]
      field_simp
    rw [he]
    exact (mul_le_mul_of_nonneg_left (hLog.trans (mul_le_mul_of_nonneg_left hHalf (by norm_num)))
      (by positivity)).trans_eq (by ring)
  have hTerms :
      y^(1-σ)*(log ((m:ℝ)*y*H))^2/((1-σ)*H) +
        log ((r:ℝ)*H) + (log (m:ℝ))^((9/10):ℝ) + 1/ε≤S*L^((1/2):ℝ) := by
    have h₀ := hLog.trans (mul_le_mul_of_nonneg_left hHalf (by norm_num))
    have h₁ := mul_le_mul_of_nonneg_left h₀ hZ
    have h₂ := mul_le_mul_of_nonneg_left h₀ (show (0:ℝ)≤W by positivity)
    change log ((r:ℝ)*H)≤Z*log L at hR
    unfold S
    linarith only [hTerm₂,hR,h₁,h₂,hM₁,hM,hε,hHalf₁]
  have hTail : B*(S*L^((1/2):ℝ))≤u/8 := by
    have hh := mul_le_mul_of_nonneg_right hLarge (rpow_nonneg hL₀.le (1/2:ℝ))
    rw [← rpow_add hL₀] at hh
    norm_num at hh
    nlinarith only [hh,hLu]
  unfold smoothHarperLemmaOneEnvelope
  change B*(y^(1-σ-(9/10:ℝ)*ε)/(1-σ) +
    y^(1-σ)*(log ((m:ℝ)*y*H))^2/((1-σ)*H) +
    log ((r:ℝ)*H) + (log (m:ℝ))^((9/10):ℝ) + 1/ε)≤u/4
  have hMain : B*(A*u*exp (-c/8))≤u/8 := by
    have h := mul_le_mul_of_nonneg_right hmain hu.le
    convert h using 1 <;> ring
  nlinarith only [mul_le_mul_of_nonneg_left hTerm₁ hB.le,
    mul_le_mul_of_nonneg_left hTerms hB.le,hMain,hTail]

end
end Patience.Sharp
