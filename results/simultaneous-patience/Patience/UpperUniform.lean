module
public import Patience.UpperBoth
public import Patience.Extremal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform finite bounds on the two grid-game extrema -/
open Matrix Set
namespace Patience.Upper

public theorem minorBound_zero (q : ℝ) : minorBound q 0 = 1 := by
  simp [minorBound]

public theorem minorBound_one (q : ℝ) : minorBound q 1 = q := by
  unfold minorBound
  norm_num
  linear_combination (q/2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

public theorem minorBound_mono {q : ℝ} (hq : 1 ≤ q) : Monotone (minorBound q) := by
  apply monotone_nat_of_le_succ
  intro b
  match b with
  | 0 => change minorBound q 0 ≤ minorBound q 1; rwa [minorBound_zero,minorBound_one]
  | 1 =>
    change minorBound q 1 ≤ minorBound q 2
    rw [minorBound_one]
    have hroot : (4:ℝ)/3 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    have hq2 : q ≤ q^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ q) (sub_nonneg.mpr hq)]
    have h : q ≤ Real.sqrt 3 * (q^2 * (3/4)) := by
      calc q ≤ (4/3)*(q^2*(3/4)) := by linarith
           _ ≤ _ := mul_le_mul_of_nonneg_right hroot (by positivity)
    convert h using 1
    unfold minorBound; norm_num
    linear_combination (q^2 / 4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  | b+2 =>
    have hq0 : 0 ≤ q := by linarith
    have hroot : (2:ℝ) ≤ Real.sqrt (((b+2+1:ℕ):ℝ)+1) := by
      apply Real.le_sqrt_of_sq_le; push_cast; linarith [Nat.cast_nonneg (α := ℝ) b]
    have hbase : 1 ≤ (q/2)*Real.sqrt (((b+2+1:ℕ):ℝ)+1) := by
      nlinarith [mul_le_mul hq hroot (by norm_num) hq0]
    unfold minorBound
    apply mul_le_mul (Real.sqrt_le_sqrt (by push_cast; linarith)) _ (by positivity) (Real.sqrt_nonneg _)
    calc
      _ ≤ ((q/2)*Real.sqrt (((b+2+1:ℕ):ℝ)+1))^(b+2) := by
        apply pow_le_pow_left₀ (by positivity)
        apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by push_cast; linarith)) (by positivity)
      _ ≤ _ := pow_le_pow_right₀ hbase (Nat.le_succ _)

public theorem heightBound_eq_rpow (q : ℝ) (s : ℕ) :
    heightBound q s = Real.sqrt s * (1+s*q^2/4)^((s:ℝ)/2) := by
  unfold heightBound
  congr 1
  rw [← Real.rpow_natCast,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
  congr 1; ring

public theorem minorBound_eq_rpow (q : ℝ) (b : ℕ) :
    minorBound q b = (q/2)^b * ((b:ℝ)+1)^(((b:ℝ)+1)/2) := by
  unfold minorBound
  rw [mul_pow, ← mul_assoc, mul_comm (Real.sqrt _) _, mul_assoc,
    ← pow_succ']
  congr 1
  rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  push_cast; congr 1; ring

/-- The exact finite upper bound in terms of effective dimension N-k,
including costs defined as zero beyond the support. -/
public theorem rankCost_le_of_vertexBounds {ι : Type*} [Fintype ι]
    {q : ℝ} (hq : 1 ≤ q) {p : ι → ℝ} {v : ℝ} {N : ℕ}
    (hp : VertexBounds q N p v) (k : ℕ) :
    rankCost p (k+1) ≤ ((k+1 : ℕ) : ℝ) *
      (1 + ((N-(k+1):ℕ):ℝ)*minorBound q (N-(k+1))) := by
  have hq0 : 0 ≤ q := by linarith
  have hD : ∀ b, 0 ≤ minorBound q b := by intro b; unfold minorBound; positivity
  by_cases hk : k < (positiveSupport p).card
  · apply (hp.2.2 k hk).trans
    have hle := Nat.sub_le_sub_right hp.1 (k+1)
    have hR : (((positiveSupport p).card-(k+1):ℕ):ℝ) ≤ ((N-(k+1):ℕ):ℝ) := by exact_mod_cast hle
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add_right (mul_le_mul hR (minorBound_mono hq hle) (hD _) (Nat.cast_nonneg _)) 1
  · rw [rankCost_eq_zero_of_lt p (by omega : (positiveSupport p).card < k+1)]
    have := hD (N-(k+1)); positivity

public theorem P_le_rankBound (q k m n : ℕ) [NeZero m] [NeZero n] (hq : 0 < q) :
    let d := min m n - (k+1)
    P q (k+1) m n ≤ ((k+1 : ℕ) : ℝ) * (1+(d:ℝ)*minorBound q d) := by
  obtain ⟨A,ha⟩ := P_attained q (k+1) m n
  let G : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun i j => ((A i j).val : ℤ)
  have hgr : G.map (fun z : ℤ => (z : ℝ)) = gridPayoff A := by
    ext i j; simp [G,gridPayoff]
  have hG (i : Fin m) (j : Fin n) : (G i j : ℝ) ∈ Icc 0 ((q:ℤ):ℝ) := by
    have hh := Nat.le_of_lt_succ (A i j).isLt
    simp only [G, of_apply,Int.cast_natCast, mem_Icc]; exact ⟨Nat.cast_nonneg _, by exact_mod_cast hh⟩
  obtain ⟨x,y,v,h,hx,_⟩ := exists_vertex_saddle G (q:ℤ) (by positivity) hG
  rw [hgr] at h
  simp only [Fintype.card_fin, Int.cast_natCast] at hx
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  exact ha ▸ (min_le_left _ _).trans ((rowRankInf_le ⟨y,v,h⟩ _).trans (rankCost_le_of_vertexBounds hq' hx k))

public theorem U_le_rankBound (q k n : ℕ) [NeZero n] (hq : 0 < q) :
    let d := n - (k+1)
    U q (k+1) n ≤ ((k+1 : ℕ) : ℝ) * (1+(d:ℝ)*minorBound q d) :=
  (U_le_P hq _).trans (by simpa only [min_self] using P_le_rankBound q k n n hq)

end Patience.Upper
