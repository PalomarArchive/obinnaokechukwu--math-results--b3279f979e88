module

public import AdderBounds.Configuration
public import AdderBounds.Mode

@[expose] public section

/-! # Finite single-switch gain, before score penalties
The factorial cancellation is an integer identity. Only then take
base-two logs and bound the three finite losses on each shore.
-/
noncomputable section
namespace AdderBounds.Graph.Config
variable {L d K : ℕ}

lemma parameters (hd : 2 ≤ d) (hL : K ≤ L) :
    2*K ≤ L*d ∧ K ≤ (d-1)*K ∧ (d-1)*K ≤ L*d ∧ L ≤ L*d := by
  have hm := Nat.mul_le_mul hd hL
  have hb := Nat.mul_le_mul (show 1 ≤ d-1 by omega) (le_refl K)
  have hl := Nat.mul_le_mul (le_refl L) (show 1 ≤ d by omega)
  rw [mul_comm d] at hm
  rw [one_mul] at hb
  rw [mul_one] at hl
  refine ⟨hm,hb,?_,hl⟩
  rw [mul_comm (d-1)]
  exact Nat.mul_le_mul hL (Nat.sub_le _ _)

private lemma adjust {D : ℕ} (hK : 0 < K) (hk : K ≤ D) :
    D.choose (K-1) * (K-1).factorial * (D-K+1) = D.choose K * K.factorial := by
  have ha := Nat.choose_succ_right_eq D (K-1)
  rw [show K-1+1 = K by omega, show D-(K-1) = D-K+1 by omega] at ha
  have hf : K.factorial = K * (K-1).factorial := by
    have := Nat.factorial_succ (K-1)
    rwa [Nat.sub_add_cancel hK] at this
  rw [mul_right_comm, ← ha, hf, mul_assoc]

private lemma reduce_nat {M D : ℕ} (hK : 0 < K) (hk : K ≤ D) (hm : 2*K ≤ M) :
    (L.choose K^2 * (K-1).factorial^2 * d^(2*K) * D.choose (K-1)^2 * (M-(2*K-1)).factorial) *
      ((D-K+1)^2 * (M.choose (2*K) * (2*K).choose K)) =
    ((L.choose K * d^K * D.choose K)^2 * (M-2*K+1)) * M.factorial := by
  have h₂ := Nat.choose_mul_factorial_mul_factorial (show K ≤ 2*K by omega)
  rw [show 2*K-K = K by omega] at h₂
  have h₃ := Nat.choose_mul_factorial_mul_factorial hm
  rw [← h₂] at h₃
  rw [show M-(2*K-1) = M-2*K+1 by omega, Nat.factorial_succ, pow_mul' d]
  calc
    _ = (L.choose K * d^K)^2 * (D.choose (K-1) * (K-1).factorial * (D-K+1))^2 *
        (M-2*K+1) * (M.choose (2*K) * (2*K).choose K * (M-2*K).factorial) := by ring
    _ = _ := by rw [adjust hK hk, ← h₃]; ring

theorem Z_reduce (hd : 2 ≤ d) (hK : 2 ≤ K) (hL : K ≤ L) :
    let D := (d-1)*K
    let M := L*d
    Z L d K = ((L.choose K : ℝ) * (d:ℝ)^K * D.choose K / ((D-K+1:ℕ):ℝ))^2 *
      (M-2*K+1:ℕ) / ((M.choose (2*K):ℝ) * (2*K).choose K) := by
  intro D M
  obtain ⟨hm,hk,_⟩ := parameters hd hL
  have hs : 0 < M.choose (2*K) := Nat.choose_pos hm
  have ht : 0 < (2*K).choose K := Nat.choose_pos (by omega)
  rw [Z, div_pow, div_mul_eq_mul_div, div_div]
  have hf : 0 < (L*d).factorial := Nat.factorial_pos _
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  exact_mod_cast reduce_nat (L:=L) (d:=d) (M:=M) (D:=D) (by omega : 0<K) hk hm

theorem Z_pos (hd : 2 ≤ d) (hK : 2 ≤ K) (hL : K ≤ L) : 0 < Z L d K := by
  obtain ⟨hm,hk,_⟩ := parameters hd hL
  have h₁ := Nat.choose_pos hL
  have h₂ := Nat.choose_pos hk
  have h₃ := Nat.choose_pos hm
  have h₄ := Nat.choose_pos (show K ≤ 2*K by omega)
  have h₅ : 0 < d := by omega
  rw [Z_reduce hd hK hL]
  positivity

private lemma logZ (hd : 2 ≤ d) (hK : 2 ≤ K) (hL : K ≤ L) :
    let D := (d-1)*K
    let M := L*d
    Real.logb 2 (Z L d K) =
      2*(bit (L.choose K) + K*bit d + bit (D.choose K) - bit (D-K+1)) +
        bit (M-2*K+1) - (bit (M.choose (2*K)) + bit ((2*K).choose K)) := by
  intro D M
  obtain ⟨hm,hk,_⟩ := parameters hd hL
  have h₁ := Nat.choose_pos hL
  have h₂ := Nat.choose_pos hk
  have h₃ := Nat.choose_pos hm
  have h₄ := Nat.choose_pos (show K ≤ 2*K by omega)
  have h₅ : 0 < d := by omega
  rw [Z_reduce hd hK hL, Real.logb_div (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_div (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_mul (by positivity) (by positivity), Nat.cast_ofNat]
  rfl

lemma bit_nonneg (n : ℕ) : 0 ≤ bit (n+1) :=
  Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr (Nat.succ_pos _))

lemma choose_upper (n k : ℕ) (hk : k ≤ n) : bit (n.choose k) ≤ n := by
  have h := bit_mono (Nat.choose_pos hk) (Nat.choose_le_two_pow n k)
  have h2 : bit 2 = 1 := by
    rw [bit, Nat.cast_ofNat, Real.logb]; exact div_self (Real.log_pos (by norm_num : 1 < (2:ℝ))).ne'
  rwa [bit_pow,h2,mul_one] at h

theorem forest_log (hd : 2 ≤ d) (hK : 2 ≤ K) (hL : K ≤ L)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    let D := (d-1)*K
    let M := L*d
    2*H L K + 2*K*(bit d + Real.logb 2 p) + 2*H D K - H M (2*K) - 2*K - 6*bit (M+1)
      ≤ Real.logb 2 (p^(2*K-1) * Z L d K) := by
  intro D M
  obtain ⟨hm,hk,hD,hM⟩ := parameters hd hL
  have hz := Z_pos hd hK hL
  have hlog := (Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
    (pow_pos hp (2*K)) (pow_pos hp (2*K-1))).mpr
      (pow_le_pow_of_le_one hp.le hp' (Nat.sub_le _ _))
  have h₁ := bit_mono (Nat.succ_pos _) (Nat.succ_le_succ hD)
  have h₂ := bit_mono (Nat.succ_pos _) (Nat.succ_le_succ hM)
  have h₃ := bit_mono (Nat.succ_pos _) (Nat.succ_le_succ ((Nat.sub_le D K).trans hD))
  have h₄ := choose_upper (2*K) K (by omega)
  rw [Real.logb_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  rw [Nat.cast_mul, Nat.cast_ofNat] at h₄
  rw [Real.logb_mul (pow_pos hp _).ne' hz.ne', logZ hd hK hL]
  linarith only [hlog, h₁, h₂, h₃, h₄, bit_nonneg (M-2*K), (choose_entropy hL).1,
    (choose_entropy hk).1, (choose_entropy hm).2]

end AdderBounds.Graph.Config
