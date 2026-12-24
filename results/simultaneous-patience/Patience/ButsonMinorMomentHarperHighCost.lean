module
public import Patience.ButsonMinorMomentHarperSpacingCard
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Explicit pruning scales for Harper (4.2), once the actual
major pointwise decay is available. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
noncomputable section

/-- At Q=ceil(B v⁻⁴), the two quadratic spacing terms are
absorbable and the linear term fits the needed v^-49/20 budget.
The source large-amplitude branch uses exponent 39/40. -/
theorem harperHigh_cost_eventual {C D : ℝ} (hC : 0<C) (hD : 0≤D) :
    ∃ B : ℝ, 1≤B ∧ ∀ᶠ X : ℕ in atTop, ∀ v : ℝ,
      (X:ℝ)^(-(1:ℝ)/10000)≤v → v≤1 →
      let S := B*v^(-(4:ℝ))
      let Q := ⌈S⌉₊
      let Δ := (Q:ℝ)/(X:ℝ)
      let T := D*S^((1:ℝ)/40)
      0<S ∧ 0<Q ∧ 1/(X:ℝ)≤Δ ∧ Δ≤1/2 ∧
      D*S^((1:ℝ)/40-1)≤v^2/2 ∧
      C*T*log (1+(X:ℝ)*Δ)*((Q:ℝ)/X+(Q:ℝ)^(-(1:ℝ)))≤v^2/4 ∧
      4*C*T*log (1+(X:ℝ)*Δ)*(Q:ℝ)^((1:ℝ)/200)/v^2 ≤
        (160*C*D*(2*B)^((2:ℝ)/25))*v^(-(49:ℝ)/20) := by
  have h1 : Tendsto (fun x : ℝ => D*x^(-(39:ℝ)/40)) atTop (nhds 0) := by
    simpa only [neg_div,mul_zero] using
      (tendsto_rpow_neg_atTop (show (0:ℝ)<39/40 by norm_num)).const_mul D
  have h2 : Tendsto (fun x : ℝ => 40*C*D*x^(-(37:ℝ)/40)) atTop (nhds 0) := by
    simpa only [neg_div,mul_zero] using
      (tendsto_rpow_neg_atTop (show (0:ℝ)<37/40 by norm_num)).const_mul (40*C*D)
  obtain ⟨B,hB,hB1,hB2⟩ :=
    ((eventually_ge_atTop (1:ℝ)).and
      ((h1.eventually (eventually_le_nhds (show (0:ℝ)<1/2 by norm_num))).and
       (h2.eventually (eventually_le_nhds (show (0:ℝ)<1/8 by norm_num))))).exists
  refine ⟨B,hB,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hX9 : Tendsto (fun X : ℕ => (X:ℝ)^((9:ℝ)/100)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/100)).comp ht
  have hX49 : Tendsto (fun X : ℕ => (X:ℝ)^((49:ℝ)/100)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<49/100)).comp ht
  have hXR : Tendsto (fun X : ℕ => (X:ℝ)^((9:ℝ)/10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/10)).comp ht
  filter_upwards [hX9.eventually_ge_atTop (2*B),hX49.eventually_ge_atTop (320*C*D),
    hXR.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)] with X hXB hXC hXD hX
  intro v hv hv1
  dsimp only
  let S := B*v^(-(4:ℝ))
  let Q := ⌈S⌉₊
  let Δ := (Q:ℝ)/(X:ℝ)
  let T := D*S^((1:ℝ)/40)
  let W := log (1+(Q:ℝ))
  have hX1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hX0 := zero_lt_one.trans_le hX1
  have hB0 := zero_lt_one.trans_le hB
  have hv0 : 0<v := (rpow_pos_of_pos hX0 _).trans_le hv
  have hS1 : 1≤S := one_le_mul_of_one_le_of_one_le hB
    (by rw [←rpow_zero v]; exact rpow_le_rpow_of_exponent_ge hv0 hv1 (by norm_num))
  have hS0 := zero_lt_one.trans_le hS1
  have hSQ : S≤Q := Nat.le_ceil _
  have hQ1 : (1:ℝ)≤Q := hS1.trans hSQ
  have hQ0 := zero_lt_one.trans_le hQ1
  have hQNat : 0<Q := by exact_mod_cast hQ0
  have hQup : (Q:ℝ)≤2*S := (Nat.ceil_lt_add_one hS0.le).le.trans (by linarith)
  have hSv : S≤B*(X:ℝ)^((4:ℝ)/10000) := by
    have hh := rpow_le_rpow_of_nonpos (rpow_pos_of_pos hX0 (-(1:ℝ)/10000)) hv
      (by norm_num : (-(4:ℝ))≤0)
    rw [←rpow_mul hX0.le,show (-(1:ℝ)/10000)*(-(4:ℝ))=4/10000 by norm_num] at hh
    exact mul_le_mul_of_nonneg_left hh hB0.le
  have hQX : (Q:ℝ)≤(X:ℝ)^((1:ℝ)/10) := by
    calc
      _ ≤ 2*S := hQup
      _ ≤ 2*(B*(X:ℝ)^((4:ℝ)/10000)) := mul_le_mul_of_nonneg_left hSv (by norm_num)
      _ = (2*B)*(X:ℝ)^((4:ℝ)/10000) := by ring
      _ ≤ (X:ℝ)^((9:ℝ)/100)*(X:ℝ)^((4:ℝ)/10000) :=
        mul_le_mul_of_nonneg_right hXB (by positivity)
      _ ≤ _ := by rw [←rpow_add hX0]; exact rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hΔ : Δ≤1/2 := by
    refine (div_le_div_of_nonneg_right hQX hX0.le).trans ?_
    rw [←rpow_sub_one hX0.ne',show (1:ℝ)/10-1=-((9:ℝ)/10) by norm_num,rpow_neg hX0.le,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) hXD
  have hΔlo : 1/(X:ℝ)≤Δ := div_le_div_of_nonneg_right hQ1 hX0.le
  have hTail : D*S^((1:ℝ)/40-1)≤v^2/2 := by
    have hh : S^((1:ℝ)/40-1)=B^(-(39:ℝ)/40)*v^((39:ℝ)/10) := by
      dsimp [S]
      rw [show (1:ℝ)/40-1= -(39:ℝ)/40 by norm_num,mul_rpow hB0.le (by positivity),
        ←rpow_mul hv0.le]
      norm_num
    rw [hh,←mul_assoc]
    have hhi : v^((39:ℝ)/10)≤v^2 :=
      (rpow_le_rpow_of_exponent_ge hv0 hv1 (by norm_num : (2:ℝ)≤39/10)).trans_eq (rpow_two _)
    exact (mul_le_mul hB1 hhi (by positivity) (by norm_num)).trans_eq (by ring)
  have hWT : log (1+(X:ℝ)*Δ)=W := by dsimp [W,Δ]; rw [mul_comm,div_mul_cancel₀ _ hX0.ne']
  have hW : W≤40*(Q:ℝ)^((1:ℝ)/20) := by
    have h := log_le_rpow_div (show 0≤1+(Q:ℝ) by positivity) (by norm_num : (0:ℝ)<1/20)
    change W≤_ at h
    refine h.trans ?_
    have hq : (1:ℝ)+(Q:ℝ)≤2*(Q:ℝ) := by linarith
    have hp := rpow_le_rpow (show 0≤1+(Q:ℝ) by positivity) hq (by norm_num : (0:ℝ)≤1/20)
    rw [mul_rpow (by norm_num) hQ0.le] at hp
    have hh : (2:ℝ)^((1:ℝ)/20)≤2 := (rpow_le_rpow_of_exponent_le (by norm_num)
      (by norm_num : (1:ℝ)/20≤1)).trans_eq (rpow_one _)
    exact (div_le_div_of_nonneg_right (hp.trans (mul_le_mul_of_nonneg_right hh (by positivity)))
      (by norm_num : (0:ℝ)≤1/20)).trans_eq (by ring)
  have hw0 : 0≤W := by dsimp [W]; exact log_nonneg (by linarith)
  have hT : T≤D*(Q:ℝ)^((1:ℝ)/40) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow hS0.le hSQ (by norm_num)) hD
  have hT0 : 0≤T := by dsimp [T]; positivity
  have hMain : C*T*W≤40*C*D*(Q:ℝ)^((3:ℝ)/40) := by
    calc
      _ ≤ C*(D*(Q:ℝ)^((1:ℝ)/40))*(40*(Q:ℝ)^((1:ℝ)/20)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT hC.le) hW hw0 (by positivity)
      _ = _ := by
        have he : (Q:ℝ)^((1:ℝ)/40)*(Q:ℝ)^((1:ℝ)/20)=(Q:ℝ)^((3:ℝ)/40) := by
          rw [←rpow_add hQ0]; norm_num
        rw [←he]; ring
  have hInv : (C*T*W)*(Q:ℝ)^(-(1:ℝ))≤v^2/8 := by
    refine (mul_le_mul_of_nonneg_right hMain (by positivity)).trans ?_
    have he : (Q:ℝ)^((3:ℝ)/40)*(Q:ℝ)^(-(1:ℝ))=(Q:ℝ)^(-(37:ℝ)/40) := by
      rw [←rpow_add hQ0]; norm_num
    rw [mul_assoc (40*C*D),he]
    have hh := rpow_le_rpow_of_nonpos hS0 hSQ (show (-(37:ℝ)/40)≤0 by norm_num)
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    have heS : S^(-(37:ℝ)/40)=B^(-(37:ℝ)/40)*v^((37:ℝ)/10) := by
      dsimp [S]
      rw [mul_rpow hB0.le (by positivity),←rpow_mul hv0.le]
      norm_num
    rw [heS,←mul_assoc]
    have hvPow : v^((37:ℝ)/10)≤v^2 :=
      (rpow_le_rpow_of_exponent_ge hv0 hv1 (by norm_num : (2:ℝ)≤37/10)).trans_eq (rpow_two _)
    exact (mul_le_mul hB2 hvPow (by positivity) (by norm_num)).trans_eq (by ring)
  have hXterm : (C*T*W)*((Q:ℝ)/(X:ℝ))≤v^2/8 := by
    refine (mul_le_mul_of_nonneg_right hMain (by positivity)).trans ?_
    have he : (40*C*D*(Q:ℝ)^((3:ℝ)/40))*((Q:ℝ)/X) =
        (40*C*D)*((Q:ℝ)^((43:ℝ)/40)/(X:ℝ)) := by
      have h := rpow_add_one hQ0.ne' ((3:ℝ)/40)
      rw [show (3:ℝ)/40+1=43/40 by norm_num] at h
      rw [h]
      ring
    rw [he]
    have hPower : (Q:ℝ)^((43:ℝ)/40)/(X:ℝ)≤(X:ℝ)^(-(1:ℝ)/2) := by
      refine (div_le_div_of_nonneg_right (rpow_le_rpow hQ0.le hQX (by norm_num)) hX0.le).trans ?_
      rw [←rpow_mul hX0.le,←rpow_sub_one hX0.ne']
      exact rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    refine (mul_le_mul_of_nonneg_left hPower (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_right hXC (rpow_nonneg hX0.le (-(1:ℝ)/2))
    rw [←rpow_add hX0] at h
    have hh : (X:ℝ)^((49:ℝ)/100+(-(1:ℝ)/2))≤v^2 := by
      refine (rpow_le_rpow_of_exponent_le hX1
        (show (49:ℝ)/100+(-(1:ℝ)/2)≤(-(1:ℝ)/10000)*2 by norm_num)).trans ?_
      rw [rpow_mul hX0.le,rpow_two]
      exact pow_le_pow_left₀ (rpow_nonneg hX0.le _) hv 2
    linarith only [h,hh]
  refine ⟨hS0,hQNat,hΔlo,hΔ,hTail,?_,?_⟩
  · change C*T*log (1+(X:ℝ)*Δ)*((Q:ℝ)/X+(Q:ℝ)^(-(1:ℝ)))≤v^2/4
    rw [hWT]
    nlinarith only [hInv,hXterm]
  · change 4*C*T*log (1+(X:ℝ)*Δ)*(Q:ℝ)^((1:ℝ)/200)/v^2≤_
    rw [hWT]
    have hpower : (Q:ℝ)^((2:ℝ)/25)≤(2*B)^((2:ℝ)/25)*v^(-(8:ℝ)/25) := by
      refine (rpow_le_rpow hQ0.le hQup (by norm_num)).trans_eq ?_
      have he : 2*S=(2*B)*v^(-(4:ℝ)) := by dsimp [S]; ring
      rw [he,mul_rpow (by positivity) (by positivity),←rpow_mul hv0.le]
      norm_num
    calc
      _ ≤ (4*(40*C*D*(Q:ℝ)^((3:ℝ)/40)))*(Q:ℝ)^((1:ℝ)/200)/v^2 := by
        convert div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMain (by norm_num : (0:ℝ)≤4))
            (rpow_nonneg hQ0.le ((1:ℝ)/200))) (sq_nonneg v) using 1; ring
      _ = (160*C*D)*(Q:ℝ)^((2:ℝ)/25)/v^2 := by
        have he : (Q:ℝ)^((3:ℝ)/40)*(Q:ℝ)^((1:ℝ)/200)=(Q:ℝ)^((2:ℝ)/25) := by
          rw [←rpow_add hQ0]; norm_num
        rw [←he]; ring
      _ ≤ (160*C*D)*((2*B)^((2:ℝ)/25)*v^(-(8:ℝ)/25))/v^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by positivity)) (sq_nonneg v)
      _ = (160*C*D*(2*B)^((2:ℝ)/25))*v^(-(58:ℝ)/25) := by
        have he : v^(-(8:ℝ)/25)/v^2=v^(-(58:ℝ)/25) := by
          rw [←rpow_natCast v 2,←rpow_sub hv0]; norm_num
        rw [←he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_ge hv0 hv1 (by norm_num)) (by positivity)

end
end Patience.Sharp
