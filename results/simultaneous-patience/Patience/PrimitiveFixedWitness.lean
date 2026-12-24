module
public import Patience.PrimitiveSparseWitness

/-! # Fixed row/column support witnesses in the product experiment -/

namespace Patience.Primitive
open Matrix FiniteLaw

/-- Values recorded on the revealed test columns. -/
@[expose] public def witnessRows {t n : ℕ} (S : Finset (Fin n))
    (w : Fin t → S) (base sign : Fin n → Fin (t+1) → ℤ) (x : S → Fin (t+1) → Bool) :
    Matrix (Fin t) (Fin (t+1)) ℤ :=
  Matrix.of fun j => sparseColumn (base (w j)) (sign (w j)) (x (w j))

/-- Include exact integer vanishing as modulus zero. A prime not acting on all
the selected variables is not an admissible cofactor witness. -/
@[expose] public noncomputable def witnessModuli {t : ℕ} (W : Matrix (Fin t) (Fin (t+1)) ℤ)
    (y : Fin (t+1) → ℤ) : Finset ℕ := by
  classical
  exact (insert 0 (complete W y).det.natAbs.primeFactors).filter
    (fun p => ∀ i, (cofactor W i : ZMod p) ≠ 0)

/-- Primitive-lemma estimate for *one fixed* choice of the t pivot columns and one
extra witness column, restricted to t+1 rows. The event uses the sampled cofactor
and its sampled determinant, not a list of primes fixed in advance. -/
public theorem fixed_sparse_witness_probability {t n h : ℕ} (hh : 42 ≤ h) (hth : t+1 ≤ h)
    (S : Finset (Fin n)) (w : Fin t → S) (last : S) (base sign : Fin n → Fin (t+1) → ℤ)
    (hsgn : ∀ j i, sign j i = 1 ∨ sign j i = -1)
    (hb : ∀ j i (x : Fin (t+1) → Bool), |(sparseColumn (base j) (sign j) x i:ℝ)| ≤
      Real.exp (20*(h:ℝ))) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/2) :
    (independent (fun _ : Fin n => bits (Fin (t+1)) u hu.le (by linarith))).prob
      (fun x => let W := witnessRows S w base sign (fun z => x z)
                let y := sparseColumn (base last) (sign last) (x last)
                ∃ p ∈ witnessModuli W y, ∀ j : {j // j ∉ S},
                  ∑ i, (cofactor W i : ZMod p)*(sparseColumn (base j) (sign j) (x j) i : ZMod p) = 0) ≤
      (h^3+1:ℕ)*Real.exp (-min (((t+1:ℕ):ℝ)*u) 1/8)^(Fintype.card {j // j ∉ S}) := by
  classical
  let W := witnessRows S w base sign
  let y := fun (x : S → Fin (t+1) → Bool) => sparseColumn (base last) (sign last) (x last)
  let list := fun x => witnessModuli (W x) (y x)
  have hcard (x) : (list x).card ≤ h^3+1 := by
    have hbound (i j) : |((complete (W x) (y x) i j):ℝ)| ≤ Real.exp (20*(h:ℝ)) := by
      induction i using Fin.lastCases with
      | last => simpa [y] using hb last j (x last)
      | cast i => simpa [W,witnessRows] using hb (w i) j (x (w i))
    have h := witness_prime_budget hh hth (complete (W x) (y x)) hbound
    refine (Finset.card_filter_le ..).trans ?_
    exact (Finset.card_insert_le ..).trans (by omega)
  apply witness_tests_bound (a := fun _ : Fin n => Fin (t+1) → Bool)
    (fun _ : Fin n => bits (Fin (t+1)) u hu.le (by linarith)) S list (h^3+1) hcard (fun x p j z =>
    ∑ i, (cofactor (W x) i : ZMod p)*(sparseColumn (base j) (sign j) z i : ZMod p) = 0)
    (Real.exp (-min (((t+1:ℕ):ℝ)*u) 1/8)) (Real.exp_nonneg _)
  intro x p hp j
  have hcf : ∀ i, (cofactor (W x) i : ZMod p) ≠ 0 := (Finset.mem_filter.mp hp).2
  apply cofactor_test_single _ _ _ u hu hu'
  intro i
  rcases hsgn j i with he|he <;> simp [he,hcf i]

end Patience.Primitive
