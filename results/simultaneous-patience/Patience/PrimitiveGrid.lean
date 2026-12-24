module
public import Patience.PrimitiveBounded
public import Patience.PrimitiveBatch
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! # From a primitive rectangular matrix to a grid inverse (§4) -/

namespace Patience.Primitive

open Matrix

/-- One bit bound works for both the appended row and the exceptional columns. -/
@[expose] public def encodingBits (h q : ℕ) := (Nat.log 2 (1+h*max q (h^20))) + 1

/-- The bit allowance in the exact count grows at most logarithmically in hq. -/
public theorem encodingBits_le {h q : ℕ} (hh : 0 < h) (hq : 0 < q) :
    encodingBits h q ≤ 21*(Nat.log 2 (h*q)+1)+1 := by
  let H := h*q
  let L := Nat.log 2 H + 1
  have hH : 0 < H := Nat.mul_pos hh hq
  have hhH : h ≤ H := Nat.le_mul_of_pos_right h hq
  have hqH : q ≤ H := Nat.le_mul_of_pos_left q hh
  have hH20 : H ≤ H^20 := by
    calc H = H^1 := (pow_one H).symm
         _ ≤ H^20 := Nat.pow_le_pow_right hH (by decide)
  have hm : max q (h^20) ≤ H^20 := max_le (hqH.trans hH20) (Nat.pow_le_pow_left hhH 20)
  have hvol : h*max q (h^20) ≤ H^21 := by
    simpa only [pow_succ H 20, Nat.mul_comm H] using Nat.mul_le_mul hhH hm
  have hl : H < 2^L := Nat.lt_pow_succ_log_self (by decide) H
  have hlt : H^21 < (2^L)^21 := Nat.pow_lt_pow_left hl (by decide)
  have hpow : 1+h*max q (h^20) < 2^(21*L+1) := by
    rw [pow_succ (2 : ℕ) (21*L), Nat.mul_comm 21 L, pow_mul]
    omega
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by omega) hpow)

/-- A uniform numerical form of the O(log(hq)) order overhead for sixty-five exceptional
columns. -/
public theorem overhead_65 {h q s : ℕ} (hh : 0 < h) (hq : 0 < q) (hs : s ≤ 65) :
    (s+1)*(1+4*encodingBits h q) ≤ 66*(5+84*(Nat.log 2 (h*q)+1)) := by
  apply Nat.mul_le_mul (by omega)
  have := encodingBits_le hh hq
  omega

/-- When the input has s exceptional columns, (s+1) signed rows/columns are
encoded, costing exactly (s+1)(1+4b) positions. The output determinant is one
and its inverse has an entry equal to the determinant of the first h columns of B. -/
public theorem grid_inverse_of_primitive {h q : ℕ} (hh : 0 < h) (hq : 0 < q)
    (B : Matrix (Fin h) (Fin (h+1)) ℤ) (s : Finset (Fin (h+1)))
    (hprim : Finset.univ.gcd (minor B) = 1)
    (hbad : ∀ j ∈ s, ∀ i, 0 ≤ B i j ∧ B i j < (h : ℤ)^20)
    (hgood : ∀ j ∉ s, ∀ i, 0 ≤ B i j ∧ B i j ≤ (q : ℤ)) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (A : Matrix m m ℤ),
      Fintype.card m = h+1+(s.card+1)*(1+4*encodingBits h q) ∧
      A.det = 1 ∧ (∀ i j, 0 ≤ A i j ∧ A i j ≤ (q : ℤ)) ∧
      ∃ i : m, A⁻¹ i i = (B.submatrix id Fin.castSucc).det := by
  let M := max q (h^20)
  let R := 1+h*M
  let b := encodingBits h q
  have hb : 0 < b := Nat.zero_lt_succ _
  have huc : R < 2^b := Nat.lt_pow_succ_log_self (by decide) R
  have hMR : M ≤ R := by
    dsimp [R]; have := Nat.le_mul_of_pos_left M hh; omega
  have hM (i j) : |B i j| ≤ (M : ℤ) := by
    by_cases hj : j ∈ s
    · obtain ⟨hn, hu⟩ := hbad j hj i
      rw [abs_of_nonneg hn]; exact hu.le.trans (by exact_mod_cast (le_max_right q (h^20)))
    · obtain ⟨hn, hu⟩ := hgood j hj i
      rw [abs_of_nonneg hn]; exact hu.trans (by exact_mod_cast (le_max_left q (h^20)))
  obtain ⟨w, hdet, hbound, hinv⟩ := exists_bounded_det_one_completion B M hM hprim
  have hw (j : Fin (h+1)) : ((complete B w) (Fin.last h) j).natAbs < 2^b := by
    rw [complete_last]
    have hx : |w j| ≤ (R : ℤ) := by simpa [R] using hbound j
    have hz : (w j).natAbs ≤ R := by rwa [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
    exact hz.trans_lt huc
  obtain ⟨G,hG, hGI, hold, hright, hbot⟩ := compress_row (complete B w) (Fin.last h) b hw hdet
  let f : Fin (h+1) ↪ Fin (h+1) ⊕ Wires b := Function.Embedding.inl
  let t := s.map f
  have hmembership (j : Fin (h+1)) : Sum.inl j ∈ t ↔ j ∈ s := by
    change f j ∈ s.map f ↔ j ∈ s
    simp
  have hbinary (x : ℤ) (hx : x = 0 ∨ x = 1) : 0 ≤ x ∧ x ≤ (q : ℤ) := by
    rcases hx with rfl|rfl <;> omega
  have hbinary' (x : ℤ) (hx : x = 0 ∨ x = 1) : x.natAbs < 2^b := by
    have h1 : 1 ≤ R := by simp [R]
    rcases hx with rfl|rfl <;> simp only [Int.natAbs_zero, Int.natAbs_one] <;> omega
  have hbad' : ∀ y ∈ t, ∀ x, (G x y).natAbs < 2^b := by
    intro y hy x
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    change (G x (Sum.inl j)).natAbs < _
    cases x with
    | inr x => exact hbinary' _ (hbot _ _)
    | inl x =>
      refine Fin.lastCases ?_ (fun i => ?_) x
      · simp [hold]
      · rw [hold, ite_eq_right (Fin.castSucc_ne_last i), complete_castSucc]
        have hm := hM i j
        have hx : (B i j).natAbs ≤ M := by rwa [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
        exact (hx.trans hMR).trans_lt huc
  have hgood' : ∀ y ∉ t, ∀ x, 0 ≤ G x y ∧ G x y ≤ (q : ℤ) := by
    rintro (j|y) hy (x|x)
    · refine Fin.lastCases ?_ (fun i => ?_) x
      · simp [hold]
      · rw [hold, ite_eq_right (Fin.castSucc_ne_last i), complete_castSucc]
        exact hgood j (fun hj => hy ((hmembership j).2 hj)) i
    · exact hbinary _ (hbot _ _)
    · exact hbinary _ (hright _ _)
    · exact hbinary _ (hbot _ _)
  obtain ⟨e⟩ := compress_columns G t q b (by exact_mod_cast hq) hb hG hbad' hgood'
  refine ⟨e.Target, inferInstance, inferInstance, e.G, ?_, e.detG, e.grid, ?_⟩
  · rw [e.count, Fintype.card_sum, Fintype.card_fin, card_wires]
    change h+1+(1+4*b)+(s.map f).card*(1+4*b) = h+1+(s.card+1)*(1+4*b)
    rw [Finset.card_map]; ring
  · let i := Fin.last h
    refine ⟨e.inject (f i), ?_⟩
    calc
      _ = G⁻¹ (f i) (f i) := e.inverse _ _
      _ = (complete B w)⁻¹ i i := congrFun (congrFun hGI i) i
      _ = cofactor B i := hinv i
      _ = _ := cofactor_last B

end Patience.Primitive
