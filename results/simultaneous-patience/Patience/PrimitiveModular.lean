module
public import Patience.PrimitiveCompletion
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Data.Nat.Prime.Basic

/-! # Maximal minors and rank over the prime fields (§4) -/

namespace Patience.Primitive

open Matrix

/-- An h by h+1 matrix over a field has full row rank exactly when deleting some column
gives a nonzero determinant. -/
public theorem rank_eq_iff_minor {k : Type*} [Field k] {h : ℕ}
    (B : Matrix (Fin h) (Fin (h+1)) k) :
    B.rank = h ↔ ∃ j : Fin (h+1), (B.submatrix id j.succAbove).det ≠ 0 := by
  classical
  constructor
  · intro hB
    have hi : LinearIndependent k B.row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      simpa [Set.finrank, B.finrank_span_range_row] using hB.symm
    have hex : ∃ x, x ∉ Submodule.span k (Set.range B.row) := by
      by_contra! hc
      have ht : Submodule.span k (Set.range B.row) = ⊤ := by
        apply top_unique; intro v _; exact hc v
      have hf := B.finrank_span_range_row
      change Module.finrank k (Submodule.span k (Set.range B.row)) = B.rank at hf
      rw [ht, finrank_top, Module.finrank_pi, hB, Fintype.card_fin] at hf
      omega
    obtain ⟨x, hx⟩ := hex
    let C : Matrix (Fin (h+1)) (Fin (h+1)) k := Matrix.of (Fin.cons x B.row)
    have hC : C.det ≠ 0 := Matrix.nonsingular_iff_det_ne_zero.mp
      (Matrix.Nonsingular.of_linearIndependent_row (A := C) (hi.finCons hx))
    by_contra! hzero
    apply hC
    rw [Matrix.det_succ_row_zero]
    apply Finset.sum_eq_zero
    intro j _
    have hs : C.submatrix Fin.succ j.succAbove = B.submatrix id j.succAbove := by
      ext a b
      simp [C, Matrix.submatrix_apply]
    simp [hs, hzero j]
  · rintro ⟨j, hj⟩
    have bound := B.rank_submatrix_le id j.succAbove
    rw [Matrix.rank_of_det_ne_zero hj] at bound
    simpa using le_antisymm B.rank_le_card_height bound

/-- The gcd condition is equivalent to full row rank over every prime field, including
when the family of minors is identically zero. -/
public theorem primitive_iff_modular_rank {h : ℕ} (B : Matrix (Fin h) (Fin (h+1)) ℤ) :
    Finset.univ.gcd (minor B) = 1 ↔
      ∀ p : ℕ, ∀ _ : Fact p.Prime, (B.map (Int.castRingHom (ZMod p))).rank = h := by
  classical
  have hmap (p : ℕ) (j : Fin (h+1)) :
      (minor B j : ZMod p) =
      ((B.map (Int.castRingHom (ZMod p))).submatrix id j.succAbove).det :=
    (Int.castRingHom (ZMod p)).map_det_submatrix B id j.succAbove
  constructor
  · intro hg p hp
    apply (rank_eq_iff_minor (k := ZMod p) (B.map (Int.castRingHom (ZMod p)))).2
    by_contra! ha
    have hd : (p : ℤ) ∣ Finset.univ.gcd (minor B) := by
      apply Finset.dvd_gcd
      intro j _
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((hmap p j).trans (ha j))
    rw [hg] at hd
    exact hp.out.not_dvd_one (by simpa using (Int.natCast_dvd.mp hd))
  · intro hr
    let g := Finset.univ.gcd (minor B)
    change g = 1
    by_contra hg
    have hn : 0 ≤ g := Finset.Int.finsetGcd_nonneg
    have habs : g.natAbs ≠ 1 := by omega
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd habs
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨j, hj⟩ := (rank_eq_iff_minor (k := ZMod p) (B.map (Int.castRingHom (ZMod p)))).1 (hr p inferInstance)
    apply hj
    rw [← hmap]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    exact dvd_trans (Int.natCast_dvd.mpr hd) (Finset.gcd_dvd (Finset.mem_univ j))

end Patience.Primitive
