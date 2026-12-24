module
public import Patience.ButsonMinorPointGeometry
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # The block second moment in Harper §3

After the largest prime p is removed from the left factor, the
expanded pair contribution for n₁,n₂ varies only over a contiguous
interval of right quotients m'. The source bound completes this
interval and estimates its geometric progression. This file performs
that step on the literal finite sums, before estimating smooth pairs. -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- The actual lower and upper product conditions in one row, after
writing the original left factor as p*m. -/
def minorRowAllowed (X : ℕ) (B : ℝ) (p m n : ℕ) : Prop :=
  B≤((p*m*n:ℕ):ℝ) ∧ p*m*n≤X

local instance (X : ℕ) (B : ℝ) (p m n : ℕ) : Decidable (minorRowAllowed X B p m n) :=
  inferInstanceAs (Decidable (B≤((p*m*n:ℕ):ℝ) ∧ p*m*n≤X))

private theorem minorRowAllowed_iff {X : ℕ} {B : ℝ} {p m n : ℕ} (hp : 0<p) (hn : 0<n) :
    minorRowAllowed X B p m n ↔
      ⌈B/((p*n:ℕ):ℝ)⌉₊ ≤ m ∧ m < X/(p*n)+1 := by
  have hpn : 0<p*n := Nat.mul_pos hp hn
  have hpnR : (0:ℝ)<((p*n:ℕ):ℝ) := by exact_mod_cast hpn
  rw [minorRowAllowed, Nat.ceil_le, div_le_iff₀ hpnR, Nat.lt_succ_iff,
    Nat.le_div_iff_mul_le hpn]
  rw [show p*m*n=m*(p*n) by ring,Nat.cast_mul]

/-- For a fixed ordered pair n₁,n₂ the surviving m' is one literal
half-open integer interval, not an arbitrary subset. -/
theorem minorRowPair_filter_eq_Ico (X A D p n₁ n₂ : ℕ) (B : ℝ)
    (hp : 0<p) (hn₁ : 0<n₁) (hn₂ : 0<n₂) :
    ((Finset.Ico A D).filter (fun m =>
      minorRowAllowed X B p m n₁ ∧ minorRowAllowed X B p m n₂)) =
    Finset.Ico (max A (max ⌈B/((p*n₁:ℕ):ℝ)⌉₊ ⌈B/((p*n₂:ℕ):ℝ)⌉₊))
      (min D (min (X/(p*n₁)+1) (X/(p*n₂)+1))) := by
  classical
  ext m
  simp only [Finset.mem_filter,Finset.mem_Ico,minorRowAllowed_iff hp hn₁,
    minorRowAllowed_iff hp hn₂,max_le_iff,lt_min_iff]
  tauto

/-- The additive-character row over a fixed finite set of coprime or
friable candidate right factors; all product cutoffs remain literal. -/
def minorBilinearRow (S : Finset ℕ) (X p m : ℕ) (B θ : ℝ) : ℂ := by
  classical
  exact ∑ n ∈ S, if minorRowAllowed X B p m n then smoothCircleChar (((p*m*n:ℕ):ℝ)*θ) else 0

private theorem smoothCircleChar_mul_conj (x y : ℝ) :
    smoothCircleChar x * (starRingEnd ℂ) (smoothCircleChar y) = smoothCircleChar (x-y) := by
  unfold smoothCircleChar
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_mul,map_ofNat,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_sub]
  ring

/-- Exact expansion of the sum of squared norms in terms of the actual
pair-specific contiguous block and signed difference phase. -/
theorem minorBilinear_square_expand (S : Finset ℕ) (X A D p : ℕ) (B θ : ℝ)
    (hp : 0<p) (hS : ∀ n∈S, 0<n) :
    ((∑ m ∈ Finset.Ico A D, ‖minorBilinearRow S X p m B θ‖^2 : ℝ):ℂ) =
      ∑ n₁ ∈ S, ∑ n₂ ∈ S,
        ∑ m ∈ Finset.Ico
          (max A (max ⌈B/((p*n₁:ℕ):ℝ)⌉₊ ⌈B/((p*n₂:ℕ):ℝ)⌉₊))
          (min D (min (X/(p*n₁)+1) (X/(p*n₂)+1))),
          smoothCircleChar ((m:ℝ)*(((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*θ)) := by
  classical
  let v (m n : ℕ) : ℂ :=
    if minorRowAllowed X B p m n then smoothCircleChar (((p*m*n:ℕ):ℝ)*θ) else 0
  change ((∑ m ∈ Finset.Ico A D, ‖∑ n ∈ S, v m n‖^2 : ℝ):ℂ) = _
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_pow,← Complex.mul_conj',map_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ hn₁
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₂ hn₂
  rw [← minorRowPair_filter_eq_Ico X A D p n₁ n₂ B hp (hS n₁ hn₁) (hS n₂ hn₂),
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  dsimp [v]
  by_cases h₁ : minorRowAllowed X B p m n₁ <;>
    by_cases h₂ : minorRowAllowed X B p m n₂
  · simp [h₁,h₂,smoothCircleChar_mul_conj]
    congr 1
    ring
  · simp [h₁,h₂]
  · simp [h₁,h₂]
  · simp [h₁,h₂]

/-- The exact length cap, with integer phases receiving length rather
than the division by zero that would be returned by real inversion. -/
def minorGeometricCap (n : ℕ) (x : ℝ) : ℝ :=
  if ‖(x:UnitAddCircle)‖=0 then n else min (n:ℝ) (1/‖(x:UnitAddCircle)‖)

/-- The actual finite paired majorant at this stage in Harper §3.
Later source estimates must still control counts of actual friable
pairs with given residue and short real differences. -/
theorem minorBilinear_square_le_pair_cap (S : Finset ℕ) (X A D p : ℕ) (B θ : ℝ)
    (hp : 0<p) (hS : ∀ n∈S, 0<n) :
    (∑ m ∈ Finset.Ico A D, ‖minorBilinearRow S X p m B θ‖^2) ≤
      ∑ n₁ ∈ S, ∑ n₂ ∈ S,
        minorGeometricCap (D-A) (((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*θ) := by
  classical
  let f (n₁ n₂ : ℕ) : ℂ :=
    ∑ m ∈ Finset.Ico
        (max A (max ⌈B/((p*n₁:ℕ):ℝ)⌉₊ ⌈B/((p*n₂:ℕ):ℝ)⌉₊))
        (min D (min (X/(p*n₁)+1) (X/(p*n₂)+1))),
      smoothCircleChar ((m:ℝ)*(((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*θ))
  have he := congrArg Complex.re (minorBilinear_square_expand S X A D p B θ hp hS)
  rw [Complex.ofReal_re] at he
  change _ = (∑ n₁ ∈ S, ∑ n₂ ∈ S,f n₁ n₂).re at he
  rw [he]
  calc
    _ ≤ ‖∑ n₁ ∈ S,∑ n₂ ∈ S,f n₁ n₂‖ := Complex.re_le_norm _
    _ ≤ ∑ n₁ ∈ S, ‖∑ n₂ ∈ S,f n₁ n₂‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n₁ _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n₂ _ => ?_))
      let a := max A (max ⌈B/((p*n₁:ℕ):ℝ)⌉₊ ⌈B/((p*n₂:ℕ):ℝ)⌉₊)
      let d := min D (min (X/(p*n₁)+1) (X/(p*n₂)+1))
      let x := (((n₁:ℝ)-(n₂:ℝ))*(p:ℝ)*θ)
      have hlen : d-a ≤ D-A := tsub_le_tsub (min_le_left _ _) (le_max_left _ _)
      have hg := smoothCircleChar_Ico_norm_le a d x
      change ‖f n₁ n₂‖ ≤ minorGeometricCap (D-A) x
      change ‖f n₁ n₂‖ ≤ minorGeometricCap (d-a) x at hg
      refine hg.trans ?_
      unfold minorGeometricCap
      split_ifs
      · exact_mod_cast hlen
      · exact min_le_min (by exact_mod_cast hlen) le_rfl

end
end Patience.Sharp
