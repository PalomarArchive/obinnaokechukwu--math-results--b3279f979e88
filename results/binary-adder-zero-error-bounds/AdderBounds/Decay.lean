module

public import AdderBounds.Dynamics
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-! # Exact decay estimates at 1/2 and 9/500 -/

noncomputable section
open Real
namespace AdderBounds.Residual

theorem decay {j h : ℕ} (hj : 0 < j) (jh : j ≤ h) {p B : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hB : 0 ≤ B) (X d : ℕ → ℝ) (hd : Monotone d) (hh : X h ≤ B)
    (hs : ∀ m : ℕ, j < m → m ≤ h →
      X (m-1) ≤ (1-p/m)*X m + (d m - d (m-1))) :
    X j ≤ ((j:ℝ)/h)^p * B + (d h-d j) := by
  have hh' : 0 < (h:ℝ) := Nat.cast_pos.mpr (hj.trans_le jh)
  refine Nat.decreasingInduction' (P:=fun i => X i ≤ ((i:ℝ)/h)^p * B + (d h-d i)) ?_ jh ?_
  · intro i ih ji hi
    have hu : (1:ℝ) ≤ i := by exact_mod_cast hj.trans_le ji
    have hm : 0 < ((i+1:ℕ):ℝ) := by positivity
    have hv : (2:ℝ) ≤ ((i+1:ℕ):ℝ) := by push_cast;linarith
    have c₀ : 0 ≤ 1-p/((i+1:ℕ):ℝ) := by
      rw [sub_nonneg,div_le_iff₀ hm];linarith
    have c₁ : 1-p/((i+1:ℕ):ℝ) ≤ 1 := sub_le_self _ (div_nonneg (by linarith) hm.le)
    have hy : -1 ≤ -(1:ℝ) / ((i+1:ℕ):ℝ) := by rw [le_div_iff₀ hm];linarith
    have hc := one_add_mul_self_le_rpow_one_add hy hp
    rw [show 1+p*(-1/((i+1:ℕ):ℝ)) = 1-p/((i+1:ℕ):ℝ) by ring,
      show 1+ -1/((i+1:ℕ):ℝ) = i/((i+1:ℕ):ℝ) by field_simp;push_cast;ring] at hc
    have hmul := mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ (((i+1:ℕ):ℝ)/h)^p)
    rw [←mul_rpow (by positivity) (by positivity),
      div_mul_div_cancel₀ hm.ne'] at hmul
    have step := hs (i+1) (by omega) ih
    rw [Nat.add_sub_cancel] at step
    have hcost := mul_le_of_le_one_left (sub_nonneg.mpr (hd ih)) c₁
    linarith only [step,mul_le_mul_of_nonneg_left hi c₀,hcost,mul_le_mul_of_nonneg_right hmul hB]
  · simpa [hh'.ne'] using hh

theorem power : (0.036:ℝ)^((423:ℝ)/1577) < 0.411 := by
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (1577:ℕ) ≠ 0)).mp
  rw [←rpow_mul_natCast (by norm_num),show (423:ℝ)/1577*(1577:ℕ) = (423:ℕ) by norm_num,
    rpow_natCast,show (0.036:ℝ)=36/1000 by norm_num,show (0.411:ℝ)=411/1000 by norm_num,
    div_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (by decide +kernel : (36:ℕ)^423*1000^1577 < 411^1577*1000^423)

variable {r : ℕ} (hr : 0 < r) {t d : ℕ → ℝ} (hd : Dynamics (500*r) t d)
include hr hd in
private theorem middle (ht : t (500*r) ≤ ((500*r:ℕ):ℝ)*1.4601495) :
    t (250*r) ≤ (250*r:ℕ)*1.2301 := by
  let X (m : ℕ) := t m - m
  let B := ((500*r:ℕ):ℝ)*0.4602
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hh : X (500*r) ≤ B := by
    unfold X B
    push_cast at ht ⊢
    linarith
  have bound := decay (j:=250*r) (by omega) (by omega : 250*r ≤ 500*r)
    (p:=2) (by norm_num) le_rfl (by unfold B;positivity) X (fun _ => 0)
    (monotone_const) hh
  have e : X (250*r) ≤ (((250*r:ℕ):ℝ)/(500*r:ℕ))^(2:ℝ)*B + (0-0) := by
    apply bound
    intro m hm hm'
    have h := (hd.2.2.2 m (by omega) hm').2.1
    dsimp [X]
    rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    have hpm : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < m) : 0 < (m:ℝ)).ne'
    field_simp at h ⊢
    linarith only [h]
  unfold X B at e
  rw [show ((250*r:ℕ):ℝ)/(500*r:ℕ)=1/2 by push_cast;field_simp;ring,
    show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at e
  push_cast at e ⊢
  linarith

include hd in
private theorem lower (m : ℕ) (hm : m ≤ 500*r) : 2*k*m-d m ≤ t m := by
  induction m with
  | zero => simp [hd.1,hd.2.1]
  | succ m ih =>
    have h := (hd.2.2.2 (m+1) (by omega) hm).1
    rw [Nat.add_sub_cancel] at h
    push_cast
    linarith only [ih (by omega),h]

include hr hd in
theorem charge (ht : t (500*r) ≤ ((500*r:ℕ):ℝ)*1.4601495) :
    ((500*r:ℕ):ℝ)*0.00164 < d (500*r) := by
  let X (m : ℕ) := t m - k*m
  let B := ((250*r:ℕ):ℝ)*(1.2301-k)
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hh : X (250*r) ≤ B := by
    unfold X B
    linarith only [middle hr hd ht]
  have bound := decay (j:=9*r) (by omega) (by omega : 9*r ≤ 250*r)
    (p:=2000/1577) (by norm_num) (by norm_num) (by unfold B k; positivity) X d hd.2.2.1 hh
  have e : X (9*r) ≤ (((9*r:ℕ):ℝ)/(250*r:ℕ))^((2000:ℝ)/1577)*B + (d (250*r)-d (9*r)) := by
    apply bound
    intro m hm hm'
    have h := (hd.2.2.2 m (by omega) (by omega)).2.2
    have hc := hd.2.2.1 (by omega : m-1 ≤ m)
    dsimp [X]
    rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    unfold k at h ⊢
    have hpm : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < m) : 0 < (m:ℝ)).ne'
    field_simp at h ⊢
    nlinarith only [h,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m)]
  rw [show ((9*r:ℕ):ℝ)/(250*r:ℕ)=0.036 by push_cast;field_simp;ring,
      show (2000:ℝ)/1577=423/1577+1 by norm_num, Real.rpow_add_one (by norm_num)] at e
  have e' := lower hd (9*r) (by omega)
  have hpow := mul_lt_mul_of_pos_right power hp
  unfold X B k at e
  unfold k at e'
  push_cast at e e' ⊢
  linarith only [e,e',hpow,hp,hd.2.2.1 (by omega : 250*r ≤ 500*r)]
end AdderBounds.Residual
