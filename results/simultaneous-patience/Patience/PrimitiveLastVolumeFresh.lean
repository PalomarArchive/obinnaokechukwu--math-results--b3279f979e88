module
public import Patience.PrimitiveLastVolumeStream
public import Patience.PrimitiveObservedPrefix

/-! # Tube bounds against the actual random prefix in the three-phase experiment -/
open Matrix
open scoped Matrix BigOperators
namespace Patience.Primitive
open FiniteLaw

@[expose] public def lastCode {h s t f : ℕ} (q : ℕ) (S : Fin h → Fin s → Bool)
    (j : Phase s t f) (v : Fin h → EntryChoice (h^20) j) (i : Fin h) : ℝ :=
  (physicalColumn q S j v i : ℝ)

@[expose] public noncomputable def lastStream {h s t f : ℕ} (q : ℕ) (S : Fin h → Fin s → Bool)
    (x : Draw h s t f) : ℕ → Fin h → ℝ :=
  chronological (fun j => lastCode q S j (x j))

/-- A failed distance test at a single physical column in the original law. -/
@[expose] public noncomputable def lastTube {h s t f : ℕ} (q : ℕ) (S : Fin h → Fin s → Bool)
    (j : Phase s t f) (x : Draw h s t f) : Prop :=
  lastNorm (headMatrix (lastStream q S x) (timeOf j)) (lastStream q S x (timeOf j)) <
    1/(9*(h:ℝ)^2)

private theorem fresh_eval {h s t f q : ℕ} (hh : 0<h) (S : Fin h → Fin s → Bool)
    (u : ℝ) (hu : 0≤u) (hu' : u≤1) (j : Phase s t f) (c : ℝ)
    (H : ∀ M : Matrix (Fin h) (Fin (timeOf j)) ℝ,
      (independent (fun _ : Fin h => entryLaw (h^20) (Nat.pow_pos hh) u hu hu' j)).prob
        (fun w => lastNorm M (lastCode q S j w)<1/(9*(h:ℝ)^2))≤c) :
    (experiment hh u hu hu').prob (lastTube q S j)≤c := by
  classical
  let μ := fun (z : Phase s t f) => independent (fun _ : Fin h => entryLaw (h^20) (Nat.pow_pos hh) u hu hu' z)
  let code := @lastCode h s t f q S
  let E := fun y (w : Fin h → EntryChoice (h^20) j) =>
    lastNorm (observedPrefix code j y) (code j w)<1/(9*(h:ℝ)^2)
  have he : (experiment hh u hu hu').prob (lastTube q S j) =
      (independent μ).prob (fun x => E (fun z => x z) (x j)) := by
    apply prob_congr
    intro x
    simp only [E,observedPrefix_eq,lastTube,lastStream,chronological_at,code]
  rw [he,split_fresh μ j E,pair_expect _ _ E]
  calc _ ≤ ∑ y, (independent (fun z : {z // z ≠ j} => μ z)).weight y*c :=
             Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (H _) (FiniteLaw.nonneg _ _))
       _ = _ := by rw [← Finset.sum_mul,FiniteLaw.total,one_mul]

public theorem last_binary_tube {h s t f q : ℕ} (hh : 0<h) (S : Fin h → Fin s → Bool)
    (u : ℝ) (hu : 0≤u) (hu' : u≤1) (j : Fin t) (hj : s+j.val≤h) :
    (experiment (f:=f) hh u hu hu').prob (lastTube q S (.inr (.inl j))) ≤
      (1/2:ℝ)^(h-(s+j.val)) := by
  apply fresh_eval hh S u hu hu'
  intro M
  have H := binary_column_small_ball hh (lastFrame M) (lastFrame_spec M hj).1
  have hv (w : Fin h → Bool) (i : Fin h) :
      lastCode (t:=t) (f:=f) q S (.inr (.inl j)) w i = if w i then (1:ℝ) else 0 := by
    cases hw : w i <;> simp [lastCode,physicalColumn,hw]
  have he (w : Fin h → Bool) : lastCode (f:=f) q S (.inr (.inl j)) w =
      fun i => if w i then (1:ℝ) else 0 := funext (hv w)
  refine le_trans (le_of_eq (prob_congr _ (fun w => ?_))) H
  exact Iff.of_eq (congrArg (fun z : Fin h → ℝ => lastNorm M z<1/(9*(h:ℝ)^2)) (he w))

public theorem last_wide_tube {h s t f q : ℕ} (hh : 0<h) (S : Fin h → Fin s → Bool)
    (u : ℝ) (hu : 0≤u) (hu' : u≤1) (j : Fin f) (hj : s+t+j.val≤h) :
    (experiment (t:=t) hh u hu hu').prob (lastTube q S (.inr (.inr j))) ≤
      ((h:ℝ)⁻¹)^(20*(h-(s+t+j.val))) := by
  apply fresh_eval hh S u hu hu'
  intro M
  have H := wide_column_small_ball hh (lastFrame M) (lastFrame_spec M hj).1
  have hv (w : Fin h → Fin (h^20)) (i : Fin h) :
      lastCode (t:=t) (f:=f) q S (.inr (.inr j)) w i = ((w i).val:ℝ) := by
    simp [lastCode,physicalColumn]
  have he (w : Fin h → Fin (h^20)) : lastCode (t:=t) q S (.inr (.inr j)) w =
      fun i => ((w i).val:ℝ) := funext (hv w)
  refine le_trans (le_of_eq (prob_congr _ (fun w => ?_))) H
  exact Iff.of_eq (congrArg (fun z : Fin h → ℝ => lastNorm M z<1/(9*(h:ℝ)^2)) (he w))

end Patience.Primitive
