module
public import Patience.PrimitiveCompletion
public import Patience.PrimitivePrimes

/-! # Cofactor witnesses for simultaneous sparse relations (§4) -/

namespace Patience.Primitive
open Matrix

/-- A kernel vector with a nonzero last coordinate is proportional, by exact cross
multiplication, to the signed integer minors reduced in the specified field. -/
public theorem witness_proportional {k : Type} [Field k] {t : ℕ}
    (W : Matrix (Fin t) (Fin (t+1)) ℤ) (v : Fin (t+1) → k)
    (hW : (W.map (Int.castRingHom k)) *ᵥ v = 0) (i : Fin (t+1)) :
    (cofactor W i : k)*v (Fin.last t) = (cofactor W (Fin.last t) : k)*v i := by
  let z := Fin.last t
  let A := complete W (Pi.single z 1)
  let M := A.map (Int.castRingHom k)
  have he : M *ᵥ v = Pi.single z (v z) := by
    funext j
    induction j using Fin.lastCases with
    | last =>
      change ∑ l, ((complete W (Pi.single z 1) (Fin.last t) l : ℤ):k)*v l = _
      simp [complete_last,Pi.single_apply,z]
    | cast j =>
      have hj := congrFun hW j
      change ∑ l, ((complete W (Pi.single z 1) j.castSucc l : ℤ):k)*v l = _
      simpa [Pi.single_apply,z,Fin.castSucc_ne_last,Matrix.mulVec,dotProduct] using hj
  have hd : A.det = cofactor W z := by simp [A,det_complete,Pi.single_apply]
  have hmul := congrFun (congrArg (fun x => M.adjugate *ᵥ x) he) i
  simp only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
    Pi.smul_apply,smul_eq_mul,Matrix.mulVec_single] at hmul
  change M.det * v i = M.adjugate i z * v z at hmul
  have hdm : (A.det : k) = M.det := (Int.castRingHom k).map_det A
  have ham : ((A.adjugate i z : ℤ):k) = M.adjugate i z :=
    congrFun (congrFun ((Int.castRingHom k).map_adjugate A) i) z
  rw [← hdm,hd,← ham] at hmul
  simpa [A,z,adjugate_complete_last] using hmul.symm

/-- Fixed t witness columns and one test column either annihilate the cofactor
vector over the integers or reveal a nonzero determinant with the offending
prime among its prime divisors. All coefficients stay nonzero over that prime. -/
public theorem witness_alternative {t p : ℕ} [hp : Fact p.Prime] {j : Type}
    (W : Matrix (Fin t) (Fin (t+1)) ℤ) (X : j → Fin (t+1) → ℤ)
    (v : Fin (t+1) → ZMod p) (hv : ∀ i, v i ≠ 0)
    (hW : (W.map (Int.castRingHom (ZMod p))) *ᵥ v = 0)
    (hpiv : (cofactor W (Fin.last t) : ZMod p) ≠ 0)
    (hX : ∀ j, ∑ i, (X j i : ZMod p)*v i = 0) :
    (∀ i, (cofactor W i : ZMod p) ≠ 0) ∧
    (∀ j, ((complete W (X j)).det : ZMod p) = 0) ∧
    ((∀ j, (complete W (X j)).det = 0) ∨
        ∃ j, (complete W (X j)).det ≠ 0 ∧ p ∈ (complete W (X j)).det.natAbs.primeFactors) := by
  have hprop := witness_proportional W v hW
  have hcf (i) : (cofactor W i : ZMod p) ≠ 0 := by
    intro hz
    have h := hprop i
    rw [hz,zero_mul] at h
    exact (mul_ne_zero hpiv (hv i)) h.symm
  have hdet (a) : ((complete W (X a)).det : ZMod p) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (hv (Fin.last t))
    rw [det_complete,Int.cast_sum,Finset.sum_mul]
    calc
      _ = ∑ i, (cofactor W (Fin.last t) : ZMod p)*((X a i : ZMod p)*v i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Int.cast_mul]
        linear_combination (X a i : ZMod p) * hprop i
      _ = 0 := by rw [← Finset.mul_sum,hX,mul_zero]
  refine ⟨hcf,hdet,?_⟩
  by_cases H : ∀ a, (complete W (X a)).det = 0
  · exact Or.inl H
  · obtain ⟨a,ha⟩ := not_forall.mp H
    exact Or.inr ⟨a,ha,Nat.mem_primeFactors.mpr ⟨hp.out,Int.natCast_dvd.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hdet a)), mt Int.natAbs_eq_zero.mp ha⟩⟩

end Patience.Primitive
