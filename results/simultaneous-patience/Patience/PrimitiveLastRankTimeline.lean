module
public import Patience.PrimitiveLastRankPhase
public import Patience.PrimitiveTimeline
import Mathlib.Logic.Equiv.Fin.Basic
/-! # Actual chronological endpoints for the final small-prime test -/
open Matrix Finset
open scoped Matrix BigOperators
namespace Patience.Primitive.LastRank
open FiniteLaw

/-- Time labels for precisely the three-phase timeline, including the
endpoint; the parenthesization agrees with the literal number of draws. -/
@[expose] public def phaseTimes (s t f : ℕ) : Phase s t f ≃ Fin (s+t+f) :=
  ((Equiv.sumAssoc (Fin s) (Fin t) (Fin f)).symm.trans
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))).trans finSumFinEquiv

public theorem phaseTimes_val {s t f : ℕ} (j : Phase s t f) :
    (phaseTimes s t f j).val=timeOf j := by
  rcases j with a|b|c <;> rfl

/-- Rank of the prefix with either indexing, after reducing the *actual*
integer-valued chronological stream modulo p. -/
public theorem prefix_chron_rank {h s t f : ℕ} (q p : ℕ)
    (S : Fin h → Fin s → Bool) (x : Draw h s t f) :
    let X := chronological (sampledMatrix q S x).col
    ((headMatrix X (s+t)).map (Int.castRingHom (ZMod p))).rank =
      ((prefixMatrix q S (fun j=>x (.inl j)) (fun j=>x (.inr (.inl j)))).map (Int.castRingHom (ZMod p))).rank := by
  intro X
  let A := (headMatrix X (s+t)).map (Int.castRingHom (ZMod p))
  have he : A.submatrix (Equiv.refl _) finSumFinEquiv =
      (prefixMatrix q S (fun j=>x (.inl j)) (fun j=>x (.inr (.inl j)))).map (Int.castRingHom (ZMod p)) := by
    ext i j
    rcases j with j|j
    · exact congrArg (Int.castRingHom (ZMod p)) (congrFun (chronological_at (sampledMatrix q S x).col (.inl j)) i)
    · exact congrArg (Int.castRingHom (ZMod p)) (congrFun (chronological_at (sampledMatrix q S x).col (.inr (.inl j))) i)
  rw [←he,A.rank_submatrix]

public theorem full_chron_rank {h s t f : ℕ} (q p : ℕ) (S : Fin h → Fin s → Bool) (x : Draw h s t f) :
    let X := chronological (sampledMatrix q S x).col
    ((headMatrix X (s+t+f)).map (Int.castRingHom (ZMod p))).rank =
      ((sampledMatrix q S x).map (Int.castRingHom (ZMod p))).rank := by
  intro X
  let A := (headMatrix X (s+t+f)).map (Int.castRingHom (ZMod p))
  have he : A.submatrix (Equiv.refl _) (phaseTimes s t f) =
      (sampledMatrix q S x).map (Int.castRingHom (ZMod p)) := by
    ext i j
    change (X (phaseTimes s t f j).val i : ZMod p)=_
    rw [phaseTimes_val]
    exact congrArg (Int.castRingHom (ZMod p)) (congrFun (chronological_at (sampledMatrix q S x).col j) i)
  rw [←he,A.rank_submatrix]

public theorem small_primes_chronological {h s t : ℕ} (hh : 0<h) (u : ℝ)
    (hu : 0≤u) (hu' : u≤1) (q : ℕ) (S : Fin h → Fin s → Bool) :
    (experiment hh u hu hu').prob (fun x : Draw h s t 65 =>
      let X := chronological (sampledMatrix q S x).col
      ∃ p ∈ primesTo (h^6), h-((headMatrix X (s+t)).map (Int.castRingHom (ZMod p))).rank=64 ∧
        ((headMatrix X (s+t+65)).map (Int.castRingHom (ZMod p))).rank<h) ≤ 11/12+65/(h:ℝ)^7 := by
  apply le_trans (le_of_eq ?_) (small_primes_experiment (t:=t) hh u hu hu' q S)
  apply prob_congr; intro x
  exact exists_congr fun p => and_congr_right fun _ => by
    rw [prefix_chron_rank q p S x,full_chron_rank q p S x]
end Patience.Primitive.LastRank
