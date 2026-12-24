module
public import Patience.PrimitiveLastRankSum
public import Patience.PrimitiveReveal
/-! # Lifting the small-prime calculation to the original three-phase experiment -/
open Matrix Finset
open scoped Matrix BigOperators
namespace Patience.Primitive.LastRank
open FiniteLaw

/-- Product-law averaging at the actual phase boundary. The cost on each
fiber is uniform in the already sampled prefix. -/
public theorem sum_average {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    {V : i ⊕ j → Type} [∀ k,Fintype (V k)] (μ : ∀ k,FiniteLaw (V k))
    (E : ((k:i)→V (.inl k)) → ((k:j)→V (.inr k)) → Prop)
    (c : ℝ) (hc : ∀ x,(independent (fun k => μ (.inr k))).prob (E x)≤c) :
    (independent μ).prob (fun x => E (fun k => x (.inl k)) (fun k => x (.inr k)))≤c := by
  classical
  let e := Equiv.sumPiEquivProdPi V
  let μl := independent (fun k => μ (.inl k))
  let μr := independent (fun k => μ (.inr k))
  have split : (independent μ).prob (fun x => E (fun k => x (.inl k)) (fun k => x (.inr k))) =
      (pair μl μr).prob (fun xy => E xy.1 xy.2) := by
    unfold prob; rw [←e.sum_comp]
    apply sum_congr rfl; intro x _
    change (if E (fun k=>x (.inl k)) (fun k=>x (.inr k)) then _ else 0) =
       (if E (fun k=>x (.inl k)) (fun k=>x (.inr k)) then _ else 0)
    by_cases he : E (fun k=>x (.inl k)) (fun k=>x (.inr k))
    · simp only [he,ite_true,pair,μl,μr,independent_weight]
      exact Fintype.prod_sum_type _
    · simp [he]
  rw [split,pair_expect μl μr E]
  calc _ ≤ ∑ x,μl.weight x*c := sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hc x) (μl.nonneg x))
       _ = c := by rw [←sum_mul,μl.total,one_mul]

public theorem phase_average {h s t f : ℕ} (hh : 0<h) (u : ℝ) (hu : 0≤u) (hu' : u≤1)
    (E : (Fin s → Fin h → Bool) → (Fin t → Fin h → Bool) → (Fin f → Fin h → Fin (h^20)) → Prop)
    (c : ℝ) (he : ∀ a b,
      (independent (fun _ : Fin f => independent (fun _ : Fin h => uniformFin (h^20) (Nat.pow_pos hh)))).prob
        (E a b) ≤ c) :
    (experiment hh u hu hu').prob (fun x : Draw h s t f => E (fun j => x (.inl j))
        (fun j => x (.inr (.inl j))) (fun j => x (.inr (.inr j)))) ≤ c := by
  let V (j : Phase s t f) := Fin h → EntryChoice (h^20) j
  let μ (j : Phase s t f) : FiniteLaw (V j) := independent (fun _ : Fin h =>
    entryLaw (h^20) (Nat.pow_pos hh) u hu hu' j)
  refine sum_average (V:=V) μ (fun a r => E a (fun j=>r (.inl j)) (fun j=>r (.inr j))) c ?_
  intro a
  exact sum_average (V:=fun j => V (.inr j)) (fun j => μ (.inr j)) (E a) c (he a)

@[expose] public def prefixMatrix {h s t : ℕ} (q : ℕ) (signPlus : Fin h → Fin s → Bool)
    (a : Fin s → Fin h → Bool) (b : Fin t → Fin h → Bool) : Matrix (Fin h) (Fin s ⊕ Fin t) ℤ :=
  Matrix.of fun i j => match j with
  | .inl k => if signPlus i k then (if a k i then 1 else 0) else (if a k i then (q:ℤ)-1 else q)
  | .inr k => if b k i then 1 else 0

/-- Exact reindexing between the append operation for the fixed-prefix calculation
and the full sparse/binary/wide matrix in the original experiment. -/
public theorem append_sample_rank {h s t f : ℕ} (q p : ℕ)
    (S : Fin h → Fin s → Bool) (x : Draw h s t f) :
    let P := prefixMatrix q S (fun j=>x (.inl j)) (fun j=>x (.inr (.inl j)))
    let A := P.map (Int.castRingHom (ZMod p))
    (fromCols A (Matrix.of fun i j => ((x (.inr (.inr j)) i).val:ZMod p))).rank =
      ((sampledMatrix q S x).map (Int.castRingHom (ZMod p))).rank := by
  intro P A
  let M := (sampledMatrix q S x).map (Int.castRingHom (ZMod p))
  let e := Equiv.sumAssoc (Fin s) (Fin t) (Fin f)
  have he : fromCols A (Matrix.of fun i j => ((x (.inr (.inr j)) i).val:ZMod p)) =
      M.submatrix (Equiv.refl _) e := by
    ext i j
    rcases j with (j|j)|j
    · rfl
    · rfl
    · simp [M,e,submatrix,fromCols,sampledMatrix]
  rw [he,M.rank_submatrix]

/-- The actual three-phase probability. The prefix condition is required only
for the prime witnessing the final loss. No probabilities conditioned on
future rank or on a future minor are used. -/
public theorem small_primes_experiment {h s t : ℕ} (hh : 0<h) (u : ℝ)
    (hu : 0≤u) (hu' : u≤1) (q : ℕ) (S : Fin h → Fin s → Bool) :
    (experiment hh u hu hu').prob (fun x : Draw h s t 65 =>
      let P := prefixMatrix q S (fun j=>x (.inl j)) (fun j=>x (.inr (.inl j)))
      ∃ p ∈ primesTo (h^6), h-(P.map (Int.castRingHom (ZMod p))).rank=64 ∧
        ((sampledMatrix q S x).map (Int.castRingHom (ZMod p))).rank<h) ≤ 11/12+65/(h:ℝ)^7 := by
  let E (a : Fin s → Fin h → Bool) (b : Fin t → Fin h → Bool) (z : Fin 65 → Fin h → Fin (h^20)) :=
    ∃ p ∈ primesTo (h^6), let A := (prefixMatrix q S a b).map (Int.castRingHom (ZMod p))
      h-A.rank=64 ∧ (fromCols A (Matrix.of fun i j => ((z j i).val:ZMod p))).rank<h
  have hh' := phase_average hh u hu hu' E (11/12+65/(h:ℝ)^7)
    (fun a b => small_primes_last hh (prefixMatrix q S a b))
  apply le_trans (le_of_eq ?_) hh'
  apply prob_congr; intro x
  dsimp only [E]
  exact exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ => by
    rw [append_sample_rank q p S x]
end Patience.Primitive.LastRank
