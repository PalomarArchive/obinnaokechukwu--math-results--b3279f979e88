module
public import Patience.PrimitiveMinimal
public import Patience.PrimitiveFixedWitness

/-! # Deterministic coverage of every small modular dependence -/

namespace Patience.Primitive
open Matrix

/-- Deterministic enumeration assigned to each fixed unordered set. -/
@[expose] public noncomputable def indices {n t : ℕ} (S : Finset (Fin n)) (h : S.card = t) : Fin t ↪ Fin n :=
  (Finset.equivFinOfCardEq h).symm.toEmbedding.trans (Function.Embedding.subtype _)

/-- There is an unordered pivot set whose canonical enumeration gives a nonsingular
minor. Its admissibility is independent of order, so no permutation factor is charged. -/
public theorem exists_pivot_set {k : Type} [Field k] {n t : ℕ}
    (U : Matrix (Fin t) (Fin n) k) (hr : U.rank = t) :
    ∃ (S : Finset (Fin n)) (hs : S.card = t), (U.submatrix id (indices S hs)).det ≠ 0 := by
  classical
  obtain ⟨f,hf⟩ := exists_nonsingular_minor U hr
  let S := Finset.univ.map f
  have hs : S.card = t := by simp [S]
  let e : Fin t ≃ S := (Equiv.subtypeUnivEquiv (fun x : Fin t => Finset.mem_univ x)).symm.trans
    (Finset.equivMap f Finset.univ)
  let σ : Equiv.Perm (Fin t) := (Finset.equivFinOfCardEq hs).symm.trans e.symm
  have hperm (i : Fin t) : f (σ i) = indices S hs i := by
    have h := congrArg Subtype.val (e.apply_symm_apply ((Finset.equivFinOfCardEq hs).symm i))
    exact h
  have heq : U.submatrix id (indices S hs) = (U.submatrix id f).submatrix id σ := by
    ext i j; simp [Matrix.submatrix_apply,hperm]
  refine ⟨S,hs,?_⟩
  rw [heq,Matrix.det_permute']
  refine mul_ne_zero ?_ hf
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh|hh <;> simp [hh]

/-- The integer witness consists of the chosen columns restricted to the chosen
rows, written as rows to match the Laplace expansion conventions. -/
@[expose] public def circuitRows {h n t : ℕ} (Y : Matrix (Fin h) (Fin n) ℤ)
    (a : Fin (t+1) → Fin h) (b : Fin t → Fin n) : Matrix (Fin t) (Fin (t+1)) ℤ :=
  Matrix.of fun j i => Y (a i) (b j)

/-- If any prime admits a sparse normal, a pair of fixed unordered sets and one
extra exposed column certify it. The characteristic of the testing form can be
zero: that case records integer vanishing and requires no union over primes.
Every unexposed column still has to satisfy the cofactor equation. -/
public theorem exists_sparse_certificate {h n g p : ℕ} [hp : Fact p.Prime] (hn : 0 < n)
    (Y : Matrix (Fin h) (Fin n) ℤ) (v : Fin h → ZMod p) (hv : v ≠ 0)
    (hvker : v ᵥ* Y.map (Int.castRingHom (ZMod p)) = 0) (hg : (rowSupport v).card ≤ g) :
    ∃ (t : ℕ) (R : Finset (Fin h)) (hr : R.card = t+1) (J : Finset (Fin n))
      (hj : J.card = t) (b : Fin n), t+1 ≤ g ∧
      let a := indices R hr
      let W := circuitRows Y a (indices J hj)
      let col := fun j i => Y (a i) j
      ∃ P ∈ witnessModuli W (col b), ∀ j, ∑ i, (cofactor W i : ZMod P)*(col j i : ZMod P) = 0 := by
  classical
  let U := Y.map (Int.castRingHom (ZMod p))
  obtain ⟨R,t,hr,ht,vdata,rdata⟩ := minimal_sparse_normal U v hv hvker hg
  let a := indices R hr
  let C := U.submatrix a id
  obtain ⟨z,hz,hzk⟩ := vdata
  change z ᵥ* C = 0 at hzk
  change (C.submatrix Fin.castSucc id).rank = t at rdata
  obtain ⟨J,hj,hpiv⟩ := exists_pivot_set _ rdata
  let b := indices J hj
  let W := circuitRows Y a b
  let col := fun j i => Y (a i) j
  have hX (j) : ∑ i, (col j i : ZMod p)*z i = 0 := by
    simpa [Matrix.vecMul,dotProduct,C,U,col,mul_comm] using congrFun hzk j
  have hW : W.map (Int.castRingHom (ZMod p)) *ᵥ z = 0 := funext fun i => hX (b i)
  have hlast : (cofactor W (Fin.last t):ZMod p) ≠ 0 := by
    rw [cofactor_last]
    change (Int.castRingHom (ZMod p)) (W.submatrix id Fin.castSucc).det ≠ 0
    rw [(Int.castRingHom (ZMod p)).map_det,← Matrix.det_transpose]
    exact hpiv
  obtain ⟨hcf,hzero,htest⟩ := witness_alternative W col z hz hW hlast hX
  have hs (P : ℕ) (j) (h : ((complete W (col j)).det : ZMod P) = 0) :
      ∑ i, (cofactor W i : ZMod P)*(col j i : ZMod P) = 0 := by simpa [det_complete] using h
  rcases htest with h | ⟨j,hj',hmem⟩
  · let j : Fin n := ⟨0,hn⟩
    refine ⟨t,R,hr,J,hj,j,ht,0,Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,?_⟩,
      fun j => hs 0 j (by rw [h j,Int.cast_zero])⟩
    intro i he
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 0).mp he
    have hc : cofactor W i = 0 := by simpa using hd
    exact hcf i (by rw [hc,Int.cast_zero])
  · exact ⟨t,R,hr,J,hj,j,ht,p,Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hmem,hcf⟩,
      fun j => hs p j (hzero j)⟩

end Patience.Primitive
