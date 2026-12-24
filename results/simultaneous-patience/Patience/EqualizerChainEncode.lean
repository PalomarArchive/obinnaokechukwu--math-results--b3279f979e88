module
public import Patience.EqualizerChainCast
public import Patience.DigitChainCertificate

/-! # The bounded integer targets are realized by the same matrices that
satisfy the quantitative row and total estimates used in the game proof. -/
open Matrix
open scoped BigOperators Matrix
namespace Patience.Conversion
open Patience.DigitChain
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public theorem realize_target {L K : ℕ} (h : K<L) (b : ι) (v : ι → ℤ)
    (hv : ∀ j, (if j=b then target L else 0) ≤ v j ∧
      v j ≤ (if j=b then target L else 0) + 16*(Fintype.card ι : ℤ)^2)
    (hcap : 16*(Fintype.card ι : ℤ)^2 < (digitWeight (K+1) : ℤ))
    (hm : 128*Fintype.card ι ≤ 2^(2*(L-K))) (hmT : 32*(Fintype.card ι : ℤ) ≤ target L) :
    ∃ U : Matrix (Idx (2*L+1)) ι ℤ, (∀ i j, U i j=0 ∨ U i j=1) ∧
      (realMatrix (R _) * realMatrix U)ᵀ *ᵥ bitVec (mask _) = realVector v ∧
      EncodedSpike (realMatrix (R _) * realMatrix U) b (scale _) (target L) (gamma L) := by
  let u := fun j => v j - (if j=b then target L else 0)
  have h0 (j : ι) : 0 ≤ u j := sub_nonneg.mpr (hv j).1
  have h1 (j : ι) : u j < (digitWeight (K+1) : ℤ) := by
    dsimp [u]; linarith [(hv j).2]
  let x := fun j => (u j).toNat
  have hx (j : ι) : x j < digitWeight (K+1) := by
    exact_mod_cast (show (x j : ℤ) < (digitWeight (K+1) : ℤ) by
      change ((u j).toNat : ℤ) < _; rw [Int.toNat_of_nonneg (h0 j)]; exact h1 j)
  obtain ⟨U,hu,ht,hr,hs⟩ := exists_controlled_encoder h b x hx hm hmT
  refine ⟨U,hu,?_,?_⟩
  · rw [← real_mul,← real_transpose,mask_cast,← real_mulVec]
    apply congrArg realVector
    funext j
    rw [ht]; change _+((u j).toNat : ℤ)=_
    rw [Int.toNat_of_nonneg (h0 j)]; dsimp [u]; ring
  · rw [← real_mul]
    constructor
    · intro i
      rw [abs_scale,le_div_iff₀ (by norm_num : (0:ℝ)<64)]
      change (∑ j : ι, |(((R (2*L+1) * U) i j : ℤ) : ℝ) - (Pi.single b (scale _ i) : ι → ℝ) j|) * 64 ≤ _
      have e (j : ι) : (Pi.single b (scale _ i) : ι → ℝ) j =
          (((if j=b then (-2:ℤ)^i.1.val else 0) : ℤ) : ℝ) := by
        by_cases he : j=b
        · subst j; simp [scale]
        · simp [he]
      simp_rw [e]
      rw [mul_comm]
      exact_mod_cast hr i
    · rw [le_div_iff₀ (by norm_num : (0:ℝ)<16)]
      have e (j : ι) : (Pi.single b ((gamma L : ℤ):ℝ) : ι → ℝ) j =
          (((if j=b then gamma L else 0) : ℤ) : ℝ) := by
        by_cases he : j=b
        · subst j; simp
        · simp [he]
      simp only [absMass, Pi.sub_apply, Pi.one_apply,vecMul,dotProduct,one_mul,e]
      rw [mul_comm]
      change 16*(∑ j, |(∑ i, (((R (2*L+1) * U) i j : ℤ):ℝ)) - 1 - _|) ≤ _
      exact_mod_cast hs

public theorem robust_real (B : Matrix ι ι ℤ) (b : ι) (v : ι → ℤ) (s : ι → Bool) (T : ℤ)
    (hb : ∀ j, (if j=b then T else 0) ≤ v j ∧
      v j ≤ (if j=b then T else 0) + 16*(Fintype.card ι : ℤ)^2)
    (hT : 32*(16*(Fintype.card ι : ℤ)^3 + Fintype.card ι) ≤ T)
    (hs : ∀ i (j : ι → Bool), 1 < choiceSign (s i) * ((fun k => (B i k : ℝ)) ⬝ᵥ
      (fun k => (v k : ℝ) - (if j k then 1 else 0)))) :
    RobustTarget (realMatrix B) b (realVector v) (fun i => choiceSign (s i)) T := by
  refine ⟨?_,fun j i => (hs i j).le,?_⟩
  · intro i; cases hh : s i <;> norm_num [choiceSign]
  · intro j
    have h' (i : ι) : 0 ≤ realVector v i - (Pi.single b (T:ℝ) : ι → ℝ) i ∧
        realVector v i - (Pi.single b (T:ℝ) : ι → ℝ) i ≤ 16*(Fintype.card ι : ℝ)^2 := by
      have h1 := (hb i).1
      have h2 := (hb i).2
      have hv' : 0 ≤ v i - (if i=b then T else 0) ∧
          v i - (if i=b then T else 0) ≤ 16*(Fintype.card ι : ℤ)^2 :=
        ⟨sub_nonneg.mpr h1,by linarith⟩
      by_cases hi : i=b
      · subst i; simp only [realVector,Pi.single_eq_same,ite_true] at *
        exact_mod_cast hv'
      · simp only [realVector,Pi.single_eq_of_ne hi,ite_eq_right hi,sub_zero] at *
        exact_mod_cast hv'
    have h := conversion_target_error (realVector v) j b T h'
    refine h.trans ((le_div_iff₀ (by norm_num : (0:ℝ)<32)).mpr ?_)
    rw [mul_comm]; exact_mod_cast hT

end Patience.Conversion
