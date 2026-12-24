module
public import Patience.PrimitivePrimes
public import Patience.PrimitiveReveal
public import Patience.PrimitiveSupported
public import Patience.PrimitiveCircuit

/-! # A fixed sparse circuit tested on the remaining independent columns -/

namespace Patience.Primitive
open Matrix FiniteLaw

/-- The forecast list for a square witness is exactly the prime divisors of its
determinant, with no dependence on the choice of pivot permutation. -/
public theorem square_prefix_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    prefixPrimes A = A.det.natAbs.primeFactors := by
  classical
  have he (f : Fin n ↪ Fin n) : (A.submatrix id f).det.natAbs = A.det.natAbs := by
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective,rfl⟩)
    have habs := Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) e A
    exact_mod_cast (show ((A.submatrix id f).det.natAbs:ℤ) = (A.det.natAbs:ℤ) by
      simpa [Int.natCast_natAbs,e] using habs)
  unfold prefixPrimes
  split
  next h => rw [he h.choose]
  next h =>
    have hh : A.det = 0 := by
      by_contra hn
      exact h ⟨Function.Embedding.refl _,hn⟩
    simp [hh]

/-- For square witnesses of any order ≤ h, use the ambient h (not the witness
order) to bound the number of prime candidates. -/
public theorem witness_prime_budget {n h : ℕ} (hh : 42 ≤ h) (hn : n ≤ h)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i j, |(A i j:ℝ)| ≤ Real.exp (20*(h:ℝ))) :
    A.det.natAbs.primeFactors.card ≤ h^3 := by
  have hr : (n:ℝ) ≤ h := by exact_mod_cast hn
  have hh' : (42:ℝ) ≤ h := by exact_mod_cast hh
  have he : (n:ℝ) ≤ Real.exp (2*(h:ℝ)) := by linarith [Real.add_one_le_exp (2*(h:ℝ))]
  have hl := prefix_list_log_budget A (h:ℝ) (Nat.cast_nonneg _) he hA
  rw [square_prefix_eq] at hl
  have hlog : (1:ℝ)/2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1; norm_num
  have H : (A.det.natAbs.primeFactors.card:ℝ) ≤ (h:ℝ)^3 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.det.natAbs.primeFactors.card) (sub_nonneg.mpr hlog),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (sub_nonneg.mpr hr),
      mul_nonneg (sq_nonneg (h:ℝ)) (sub_nonneg.mpr hh')]
  exact_mod_cast H

/-- An actual sparse column on a prescribed set of rows, with arbitrary integer
base and nonzero signed increments. Modulus zero represents exact integer equality. -/
@[expose] public def sparseColumn {t : ℕ} (base sign : Fin t → ℤ) (x : Fin t → Bool) :
    Fin t → ℤ := fun i => base i + if x i then sign i else 0

/-- A cofactor test on an actual sparse column. The shift is not assumed zero, and
the residue class may have characteristic zero (the integer case). -/
public theorem cofactor_test_single {t p : ℕ} (a base sign : Fin t → ℤ) (u : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1/2)
    (hc : ∀ i, (a i : ZMod p)*(sign i : ZMod p) ≠ 0) :
    (bits (Fin t) u hu.le (by linarith)).prob
      (fun x => (∑ i, (a i : ZMod p)*(sparseColumn base sign x i : ZMod p)) = 0) ≤
      Real.exp (-min ((t:ℝ)*u) 1/8) := by
  classical
  let c := fun i => (a i : ZMod p)*(sign i : ZMod p)
  let b := ∑ i, (a i : ZMod p)*(base i : ZMod p)
  have e (x : Fin t → Bool) : (∑ i, (a i : ZMod p)*(sparseColumn base sign x i : ZMod p)) =
      b + ∑ i, if x i then c i else 0 := by
    rw [show b = ∑ i, (a i : ZMod p)*(base i : ZMod p) from rfl,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    cases hx : x i <;> simp [sparseColumn,c,hx,mul_add]
  have H := supported_atom_bound c hc (-b) u hu hu'
  rw [prob_congr _ (F := fun x => (∑ i, if x i then c i else 0) = -b)
    (fun x => by rw [e x]; constructor <;> intro hh <;> abel_nf at * <;> grind)]
  simpa using H

end Patience.Primitive
