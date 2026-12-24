module
public import Patience.DigitChainCertificate
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Ring.GeomSum
/-! # Source parameters and signed-integer input boxes -/
@[expose] public section
namespace Patience.DigitChain
open Matrix Finset
open scoped Matrix BigOperators

theorem digitWeight_sum (n : ℕ) : (digitWeight n:ℤ) = ∑ i ∈ range (n+1), (4:ℤ)^i := by
  have h := geom_sum_mul (4:ℤ) (n+1)
  linarith [digitWeight_exact n]

theorem digitWeight_ge_pow (n : ℕ) : 4^n ≤ digitWeight n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [digitWeight,pow_succ]; omega

theorem target_at_h0 (h : ℕ) :
    target (3*h) = 4 * ∑ i ∈ range (3*h+1), (4:ℤ)^i := by rw [target,digitWeight_sum]

theorem order_at_h0 (h : ℕ) : Fintype.card (Idx (2*(3*h)+1)) = 4*(6*h+1) := by
  simp [Idx,Lane,Fintype.card_prod]; omega

theorem source_parameters {m h : ℕ} (hm : 0<m) (hbig : 128*m ≤ 4^h) :
    2*h<3*h ∧ 16*m^2 < digitWeight (2*h+1) ∧
      128*m ≤ 2^(2*(3*h-2*h)) ∧ 4*(128*(m:ℤ))^3 ≤ target (3*h) ∧
      32*(m:ℤ) ≤ target (3*h) := by
  have hh : 0<h := by
    by_contra! hn
    obtain rfl : h=0 := by omega
    norm_num at hbig
    omega
  have hsq := Nat.pow_le_pow_left hbig 2
  have hc := Nat.pow_le_pow_left hbig 3
  have hs : 16*m^2 < digitWeight (2*h+1) := by
    have hd := digitWeight_ge_pow (2*h+1)
    conv_lhs at hd => rw [pow_succ,show 2*h=h*2 by omega,pow_mul]
    nlinarith [sq_nonneg (m:ℤ)]
  have hdel : 128*m ≤ 2^(2*(3*h-2*h)) := by
    rw [show 3*h-2*h=h by omega,pow_mul]; exact hbig
  have ht : 4*(128*(m:ℤ))^3 ≤ target (3*h) := by
    have hd := digitWeight_ge_pow (3*h)
    conv_lhs at hd => rw [show 3*h=h*3 by omega,pow_mul]
    have hx : (128*m)^3 ≤ digitWeight (3*h) := hc.trans hd
    dsimp [target]
    exact_mod_cast Nat.mul_le_mul_left 4 hx
  refine ⟨by omega,hs,hdel,ht,?_⟩
  have hmp : (1:ℤ) ≤ m := by exact_mod_cast hm
  nlinarith [sq_nonneg ((m:ℤ)-1),mul_nonneg (sq_nonneg ((m:ℤ)-1)) (sub_nonneg.mpr hmp)]

theorem source_error_budget {m h : ℕ} (hm : 0<m) (hbig : 128*m ≤ 4^h) :
    64 ≤ target (3*h) ∧ 32*(16*(m:ℤ)^3+m) ≤ target (3*h) := by
  have ht := (source_parameters hm hbig).2.2.2.1
  have hmp : (1:ℤ) ≤ m := by exact_mod_cast hm
  have hc := mul_nonneg (sq_nonneg ((m:ℤ)-1)) (sub_nonneg.mpr hmp)
  constructor <;> nlinarith [sq_nonneg ((m:ℤ)-1)]

/-- The actual §5 integer target, not an assumed encoder. Input v may be any
point in the prescribed box about the dominant target coordinate. -/
theorem source_encoder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℕ) (hbig : 128*Fintype.card ι ≤ 4^h) (b : ι) (v : ι → ℤ)
    (hv : ∀ j, (if j=b then target (3*h) else 0) ≤ v j ∧
      v j ≤ (if j=b then target (3*h) else 0)+16*(Fintype.card ι : ℤ)^2) :
    ∃ U : Matrix (Idx (2*(3*h)+1)) ι ℤ, (∀ i j, U i j=0 ∨ U i j=1) ∧
      (R _ * U)ᵀ *ᵥ eta _ = v ∧
      (∀ i : Idx (2*(3*h)+1), 64*(∑ j, |(R (2*(3*h)+1)*U) i j -
        (if j=b then (-2:ℤ)^i.1.val else 0)|) ≤ (2:ℤ)^i.1.val) ∧
      16*(∑ j, |(∑ i, (R (2*(3*h)+1)*U) i j) - 1 - (if j=b then gamma (3*h) else 0)|) ≤ target (3*h) := by
  let c (j : ι) := if j=b then target (3*h) else 0
  let x (j : ι) := (v j-c j).toNat
  have hx (j : ι) : (x j:ℤ)=v j-c j := Int.toNat_of_nonneg (sub_nonneg.mpr (hv j).1)
  obtain ⟨hd,hcap,hdel,_,hT⟩ := source_parameters (Fintype.card_pos_iff.mpr ⟨b⟩) hbig
  have hb (j : ι) : x j < digitWeight (2*h+1) := by
    apply lt_of_le_of_lt _ hcap
    have hi := (hv j).2
    change v j ≤ c j + _ at hi
    have he : (x j:ℤ) ≤ 16*(Fintype.card ι:ℤ)^2 := by rw [hx]; linarith
    exact_mod_cast he
  obtain ⟨U,hU,ht,hrow,hsum⟩ := exists_controlled_encoder hd b x hb hdel hT
  refine ⟨U,hU,?_,hrow,hsum⟩
  funext j; rw [ht,hx]; change c j+(v j-c j)=v j; ring
end Patience.DigitChain
