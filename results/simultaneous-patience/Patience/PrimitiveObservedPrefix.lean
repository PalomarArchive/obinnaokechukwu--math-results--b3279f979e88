module
public import Patience.PrimitiveTimeline

/-! # Observation-safe matrices and local-to-joint ranking estimates -/

namespace Patience.Primitive
open Matrix FiniteLaw

/-- Identify the previously drawn coordinate at chronological position k; the
subtype witness explicitly says that it is not the fresh draw. -/
@[expose] public noncomputable def earlierAt {s t f : ℕ} (j : Phase s t f) (k : Fin (timeOf j)) :
    {z : Phase s t f // z≠j} :=
  let he := exists_phase_at (k.isLt.trans (timeOf_lt j))
  ⟨he.choose,fun hz => (Nat.ne_of_lt k.isLt) (he.choose_spec.symm.trans (congrArg timeOf hz))⟩

/-- The actual matrix of old entries is a function of old coordinates; no sign,
fresh rank, real determinant, or future full-rank event enters its construction. -/
@[expose] public noncomputable def observedPrefix {s t f h : ℕ} {k : Type}
    {a : Phase s t f → Type} (code : (j : Phase s t f) → a j → Fin h → k)
    (j : Phase s t f) (y : (l : {z // z≠j}) → a l) : Matrix (Fin h) (Fin (timeOf j)) k :=
  Matrix.of fun i l => code (earlierAt j l).val (y (earlierAt j l)) i

/-- Evaluate old coordinates within a full trajectory. This is pointwise equality,
not conditioning the fresh law on a later real-independence event. -/
public theorem observedPrefix_eq {s t f h : ℕ} {k : Type} [Zero k] {a : Phase s t f → Type}
    (code : (j : Phase s t f) → a j → Fin h → k) (j : Phase s t f) (x : ∀ j, a j) :
    observedPrefix code j (fun z => x z) = headMatrix (chronological (fun z => code z (x z))) (timeOf j) := by
  ext i l
  change code (earlierAt j l).val (x _) i = chronological (fun z => code z (x z)) l.val i
  simp [chronological,earlierAt,l.isLt.trans (timeOf_lt j)]

/-- Physical integer value of one sampled column, independent of the other draws. -/
@[expose] public def physicalColumn {h s t f : ℕ} (q : ℕ) (S : Fin h → Fin s → Bool) :
    (j : Phase s t f) → (Fin h → EntryChoice (h^20) j) → Fin h → ℤ
  | .inl j,x,i => if S i j then (if (show Bool from x i) then 1 else 0) else (if (show Bool from x i) then (q:ℤ)-1 else q)
  | .inr (.inl _),x,i => if (show Bool from x i) then 1 else 0
  | .inr (.inr _),x,i => ((x i).val:ℤ)

@[simp] public theorem physicalColumn_eq {h s t f : ℕ} (q : ℕ) (S : Fin h → Fin s → Bool)
    (x : Draw h s t f) (j : Phase s t f) : physicalColumn q S j (x j) = (sampledMatrix q S x).col j := by
  rcases j with a|b|c <;> rfl

public theorem physicalColumn_budget {h s t f q : ℕ} (hq : 0<q) (S : Fin h → Fin s → Bool)
    (j : Phase s t f) (x : Fin h → EntryChoice (h^20) j) (i : Fin h) :
    (physicalColumn q S j x i).natAbs ≤ max q (h^20) := by
  rcases j with a|b|c
  · cases hs : S i a <;> cases hx : (show Bool from x i) <;> simp [physicalColumn,hs,hx] <;> omega
  · cases hx : (show Bool from x i) <;> simp [physicalColumn,hx]; omega
  · have := (x i).isLt
    simp [physicalColumn]; omega

/-- A dynamically discovered list of primes in the original law. The finite guard
may involve only the old matrix, not whether the new column lies in its span. -/
public theorem large_charge_at {s t f h q : ℕ} (hh : 42≤h) (hq : 0<q) (hlq : Real.log q ≤ h)
    (S : Fin h → Fin s → Bool) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (j : Phase s t f) (hj : timeOf j ≤ h)
    (guard : Matrix (Fin h) (Fin (timeOf j)) ℤ → ℕ → Prop) (c : ℝ) (hc : 0 ≤ c)
    (H : ∀ (M : Matrix (Fin h) (Fin (timeOf j)) ℤ) (p : ℕ), guard M p →
      (independent (fun _ : Fin h => entryLaw (h^20) (Nat.pow_pos (by omega : 0<h)) u hu hu' j)).prob
        (fun y => (fun i => (physicalColumn q S j y i : ZMod p)) ∈
        (M.map (Int.castRingHom (ZMod p))).mulVecLin.range) ≤ c) :
    (experiment (s:=s) (t:=t) (f:=f) (by omega : 0<h) u hu hu').prob (fun x =>
      let M := headMatrix (chronological (fun z => (sampledMatrix q S x).col z)) (timeOf j)
      ∃ p ∈ prefixPrimes Mᵀ, guard M p ∧
        (fun i => (sampledMatrix q S x i j : ZMod p)) ∈
          (M.map (Int.castRingHom (ZMod p))).mulVecLin.range) ≤ (h^3:ℕ)*c := by
  classical
  let code := @physicalColumn h s t f q S
  let obs := observedPrefix code j
  let L := fun y => (prefixPrimes (obs y)ᵀ).filter (guard (obs y))
  let μ := fun (z : Phase s t f) => independent (fun _ : Fin h => entryLaw (h^20) (Nat.pow_pos (by omega : 0<h)) u hu hu' z)
  have hcard y : (L y).card ≤ h^3 :=
    (Finset.card_filter_le ..).trans (prefix_prime_budget hh hj hq hlq _ (fun a i =>
      physicalColumn_budget hq S (earlierAt j a).val (y (earlierAt j a)) i))
  let E := fun y p (w : Fin h → EntryChoice (h^20) j) =>
    (fun i => (code j w i : ZMod p)) ∈ ((obs y).map (Int.castRingHom (ZMod p))).mulVecLin.range
  have hb := next_from_list μ j L (h^3) hcard E c hc (fun y p hp => H (obs y) p (Finset.mem_filter.mp hp).2)
  convert hb using 1
  apply prob_congr; intro x
  have he := observedPrefix_eq code j x
  simp only [code,physicalColumn_eq] at he
  simp [L,E,obs,code,he,physicalColumn_eq,and_assoc]

end Patience.Primitive
