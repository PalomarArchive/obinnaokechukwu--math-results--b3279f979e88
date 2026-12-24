module
public import Patience.ProfileMatrix
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! # Exact amplification and hierarchy of block rows and columns -/
@[expose] public section
namespace Patience.Profile
open Matrix Finset
open scoped Matrix BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem link_action (B X : Matrix ι ι ℤ) (a b x y : ι) :
    ((B*link a b)*X) x y = B x b * X a y := by
  have hm (k : ι) : (B*link a b) x k = if k=a then B x b else 0 := by
    by_cases h : k=a
    · subst k; simp [link,Matrix.mul_single_apply_same]
    · simp [link,h]
  simp [Matrix.mul_apply,hm,ite_mul]

theorem factor_power_succ (B : Matrix ι ι ℤ) (a b x y : ι) (d : ℕ) :
    ((-(B * link a b))^(d+1)*B) x y =
      -(B x b)*(-(B a b))^d*B a y := by
  induction d generalizing x y with
  | zero => simp [link_action]
  | succ d ih =>
    rw [pow_succ' _ (d+1),Matrix.mul_assoc,Matrix.neg_mul,Matrix.neg_apply,link_action,ih,pow_succ]
    ring

theorem selected_entry_abs (B : Matrix ι ι ℤ) (a b : ι) (d : ℕ) :
    |((-(B * link a b))^d*B) a b| = |B a b|^(d+1) := by
  cases d with
  | zero => simp
  | succ d => rw [factor_power_succ]; simp only [abs_mul,abs_neg,abs_pow,pow_succ]; ring

theorem factor_abs_bound (B : Matrix ι ι ℤ) (a b x y : ι) (M : ℤ) (hb : ∀ i j, |B i j|≤M)
    (d : ℕ) : |((-(B * link a b))^d*B) x y| ≤ M^(d+1) := by
  have hM := (abs_nonneg (B a b)).trans (hb a b)
  cases d with
  | zero => simpa using hb x y
  | succ d =>
    rw [factor_power_succ,abs_mul,abs_mul,abs_pow,abs_neg,abs_neg]
    calc
      _ ≤ M*M^d*M := by gcongr <;> apply hb
      _ = _ := by simp only [pow_succ]; ring

theorem chain_grid {t : ℕ} (A : Matrix ι ι ℤ) (a b : ι) (q : ℤ) (hq : 1 ≤ q)
    (hA : ∀ x y, 0 ≤ A x y ∧ A x y ≤ q) (i j : Fin t × ι) :
    0 ≤ chain t A a b i j ∧ chain t A a b i j ≤ q := by
  change (0 ≤ (chainBlocks t A a b i.1 j.1) i.2 j.2) ∧ _
  obtain ⟨i,x⟩ := i; obtain ⟨j,y⟩ := j
  change 0 ≤ (chainBlocks t A a b i j) x y ∧ (chainBlocks t A a b i j) x y ≤ q
  by_cases hij : i=j
  · subst j; simpa [chainBlocks] using hA x y
  · by_cases he : i.val = j.val+1
    · simp only [chainBlocks,Matrix.add_apply,diagonal_apply_ne _ hij,Tour.band_apply,he,
        ite_true,pow_one,Matrix.zero_apply,zero_add,link]
      by_cases hx : b=x <;> by_cases hy : a=y <;> simp [Matrix.single,hx,hy,hq,show 0≤q by omega]
    · simp [chainBlocks,hij,he,hq.trans' (by decide : (0:ℤ)≤1)]

/-- The inverse largest magnitude is M^t (for t≥1). -/
theorem chain_max {s : ℕ} (A B : Matrix ι ι ℤ) (a b : ι) (hAB : A*B=1)
    (M : ℤ) (hM : 1≤M) (hu : ∀ i j, |B i j|≤M) (he : |B a b|=M) :
    (∀ i j, |(chain (s+1) A a b)⁻¹ i j| ≤ M^(s+1)) ∧
      |(chain (s+1) A a b)⁻¹ (Fin.last s,a) (0,b)|=M^(s+1) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩
    rw [inverse_block_entry _ A B a b hAB]
    split
    next h => exact (factor_abs_bound _ a b x y M hu _).trans (pow_le_pow_right₀ hM (by have := i.isLt; omega))
    next => exact (abs_zero (α:=ℤ)) ▸ pow_nonneg (by omega) _
  · rw [inverse_block_entry _ A B a b hAB]; simp [selected_entry_abs,he]

/-- Reversed block numbers correspond to terminal physical rows/initial physical columns. -/
theorem terminal_rows_initial_cols {t l : ℕ} (A B : Matrix ι ι ℤ) (a b : ι) (hAB : A*B=1)
    (M : ℤ) (hM : 1≤M) (hu : ∀ i j, |B i j|≤M)
    (i j : Fin t) (x y : ι) (hs : i.val<l ∨ t≤j.val+l) :
    |(chain t A a b)⁻¹ (i,x) (j,y)| ≤ M^l := by
  rw [inverse_block_entry _ A B a b hAB]
  split
  next h => exact (factor_abs_bound _ a b x y M hu _).trans (pow_le_pow_right₀ hM (by have := i.isLt; omega))
  next => exact (abs_zero (α:=ℤ)) ▸ pow_nonneg (by omega) _
end
end Patience.Profile
