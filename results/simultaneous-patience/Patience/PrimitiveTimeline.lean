module
public import Patience.PrimitiveHistory
public import Patience.PrimitiveReveal

/-! # Chronological finite products and uniformly charged observable lists -/

namespace Patience.Primitive
open Matrix FiniteLaw

/-- Actual zero-based time index in the sparse/binary/wide exposure order. -/
@[expose] public def timeOf {s t f : ℕ} : Phase s t f → ℕ
  | .inl j => j.val
  | .inr (.inl j) => s+j.val
  | .inr (.inr j) => s+t+j.val

public theorem timeOf_lt {s t f : ℕ} (j : Phase s t f) : timeOf j < s+t+f := by
  rcases j with a|b|c <;> simp only [timeOf] <;> omega

public theorem timeOf_inj {s t f : ℕ} : Function.Injective (@timeOf s t f) := by
  intro a b he
  rcases a with a|a|a <;> rcases b with b|b|b <;> simp only [timeOf] at he <;> try omega
  all_goals congr 1; congr 1; exact Fin.ext (by omega)

public theorem exists_phase_at {s t f r : ℕ} (hr : r<s+t+f) : ∃ j : Phase s t f, timeOf j=r := by
  by_cases a : r<s
  · exact ⟨.inl ⟨r,a⟩,rfl⟩
  by_cases b : r<s+t
  · exact ⟨.inr (.inl ⟨r-s,by omega⟩),by simp [timeOf]; omega⟩
  exact ⟨.inr (.inr ⟨r-(s+t),by omega⟩),by simp [timeOf]; omega⟩

/-- Chronological extension of a finite family of physical columns; padded with zero
only beyond the end of the experiment. -/
@[expose] public noncomputable def chronological {s t f h : ℕ} {k : Type} [Zero k]
    (X : Phase s t f → Fin h → k) (r : ℕ) : Fin h → k :=
  if H : r < s+t+f then X (exists_phase_at H).choose else 0

@[simp] public theorem chronological_at {s t f h : ℕ} {k : Type} [Zero k]
    (X : Phase s t f → Fin h → k) (j : Phase s t f) : chronological X (timeOf j) = X j := by
  rw [chronological,dite_eq_left (timeOf_lt j)]
  exact congrArg X (timeOf_inj (exists_phase_at (timeOf_lt j)).choose_spec)

/-- Locality: two full samples agreeing at times <r have identical prefix matrices.
In particular reassigning the fresh column changes neither rank nor the prime list. -/
public theorem headMatrix_eq_past {s t f h : ℕ} {k : Type} [Zero k] (r : ℕ)
    (X Y : Phase s t f → Fin h → k) (hXY : ∀ j, timeOf j<r → X j=Y j) :
    headMatrix (chronological X) r = headMatrix (chronological Y) r := by
  ext i j
  change chronological X j.val i = chronological Y j.val i
  by_cases H : j.val < s+t+f
  · simp only [chronological,dite_eq_left H]
    exact congrFun (hXY _ (by rw [(exists_phase_at H).choose_spec]; exact j.isLt)) i
  · simp [chronological,H]

/-- Split the one freshly sampled coordinate out of the product law; all other
coordinates may be integrated first since their original joint law is independent. -/
public theorem split_fresh {i : Type} [Fintype i] [DecidableEq i] {a : i → Type} [∀ z, Fintype (a z)]
    (μ : ∀ z, FiniteLaw (a z)) (j : i)
    (E : (∀ z : {z // z ≠ j}, a z) → a j → Prop) :
    (independent μ).prob (fun x => E (fun z => x z) (x j)) =
      (pair (independent (fun z : {z // z≠j} => μ z)) (μ j)).prob (fun xy => E xy.1 xy.2) := by
  classical
  let e := (Equiv.piSplitAt j a).trans (Equiv.prodComm _ _)
  unfold prob
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl; intro x _
  change (if E (fun z => x z) (x j) then _ else 0) = (if E (fun z => x z) (x j) then _ else 0)
  by_cases h : E (fun z => x z) (x j)
  · simp only [h,ite_true,pair,independent_weight]
    exact (Fintype.prod_eq_mul_prod_subtype_ne (fun z => (μ z).weight (x z)) j).trans (mul_comm _ _)
  · simp [h]

/-- Evaluate the fixed-history test in the *original* full product law. -/
public theorem next_from_list {i k : Type} [Fintype i] [DecidableEq i] {a : i → Type}
    [∀ z, Fintype (a z)] (μ : ∀ z, FiniteLaw (a z)) (j : i)
    (L : (∀ z : {z // z≠j}, a z) → Finset k) (m : ℕ) (hm : ∀ y, (L y).card ≤ m)
    (E : (∀ z : {z // z≠j}, a z) → k → a j → Prop)
    (c : ℝ) (hc : 0 ≤ c) (he : ∀ y p, p∈L y → (μ j).prob (E y p) ≤ c) :
    (independent μ).prob (fun x => ∃ p∈L (fun z => x z), E (fun z => x z) p (x j)) ≤ m*c := by
  rw [split_fresh μ j (fun y x => ∃ p∈L y, E y p x)]
  exact observed_list_bound _ _ L m hm E c hc he

end Patience.Primitive
