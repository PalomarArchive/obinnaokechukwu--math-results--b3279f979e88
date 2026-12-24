module
public import Patience.OrdersTensorFactorTrace

/-! # Executed staged source trace for every prepared tensor stream

The induction below supplies actual bounded executions at each
matched phase, including both physical tail moves and retirement
of the old factor.  Only the finite metadata rearm/handoff joins
the old head to the next sequential prepared record.  The cost
list is an audit annotation, not a physical stack of the program.
-/
@[expose] public section
namespace Patience.Orders.Query.TensorPreparedTrace

open Patience.Orders.Binary
open TensorNextBoundaryMachine (reusable packRetired previous_head_reusable)

abbrev Body := RadixFactorHeadMachine.Config

def load (w : ℕ) (acc : Bool) (fs : List Factor) (i j : ℕ) : TensorStreamHeadMachine.Config :=
  .load acc (bits w i) (bits w j) (TensorStreamMachine.start (TensorStreamMachine.prepared w fs))

def bitAt (f : Factor) (fs : List Factor) (i j : ℕ) : Bool :=
  (factorAt f (i/width fs) (j/width fs)).1

def leftTail (i : ℕ) (fs : List Factor) : ℕ := i%width fs

def sideBits (w i : ℕ) (fs : List Factor) : List Bool := bits w (leftTail i fs)

def nextNumeric (w i j : ℕ) (fs : List Factor) (z : Body) : Body :=
  TensorNumericRearmMachine.metadata (TensorNumericRearmMachine.routed z (sideBits w i fs) (sideBits w j fs))

def retiredBoundary (w : ℕ) (acc : Bool) (fs : List Factor) (i j : ℕ) (z : Body) :
    TensorNextBoundaryMachine.Config :=
  let c := nextNumeric w i j fs z
  .boundary acc (TensorStreamMachine.prepared w fs) c.rawL c.rawR
    (TensorNextBoundaryMachine.packRetired c (FactorRetireMachine.finished z.factor))

/-- This typed transition changes only the existing numeric control registers.
The physical bit banks were already moved by the two preceding stages. -/
inductive MetadataStep : Body → Body → Prop where
  | rearm (old : Body) : MetadataStep old (TensorNumericRearmMachine.metadata old)

structure Iteration (w : ℕ) (acc : Bool) (f : Factor) (fs : List Factor)
    (i j : ℕ) (z : Body) : Prop where
  head : Within TensorStreamHeadMachine.run (TensorStreamHeadMachine.price w f)
    (load w acc (f::fs) i j) (.ready (acc==bitAt f fs i j) (TensorStreamMachine.prepared w fs) z)
  answered : RadixFactorHeadMachine.answered z (bitAt f fs i j)
    (sideBits (w+1) i fs) (sideBits (w+1) j fs) (bits (w+1) (width fs))
  frame : RadixFactorHeadMachine.numericFrame z (sideBits (w+1) i fs) (sideBits (w+1) j fs)
  trim : Within TensorRemainderPairMachine.run (TensorRemainderPairMachine.price w)
    (TensorRemainderPairMachine.start (acc==bitAt f fs i j) (TensorStreamMachine.prepared w fs) z)
    ⟨.done,acc==bitAt f fs i j,TensorStreamMachine.prepared w fs,
      TensorNumericRearmMachine.narrowed z (sideBits w i fs) (sideBits w j fs),[]⟩
  routeLeft : Within TensorTailRoutePairMachine.run (4*w+4)
    (TensorTailRoutePairMachine.before true (TensorNumericRearmMachine.narrowed z (sideBits w i fs) (sideBits w j fs)))
    (TensorTailRoutePairMachine.before false (TensorTailRoutePairMachine.after true
      (TensorNumericRearmMachine.narrowed z (sideBits w i fs) (sideBits w j fs))))
  routeRight : Within TensorTailRoutePairMachine.run (4*w+4)
    (TensorTailRoutePairMachine.before false (TensorTailRoutePairMachine.after true
      (TensorNumericRearmMachine.narrowed z (sideBits w i fs) (sideBits w j fs))))
    ⟨.done,TensorNumericRearmMachine.routed z (sideBits w i fs) (sideBits w j fs),[]⟩
  metadata : MetadataStep (TensorNumericRearmMachine.routed z (sideBits w i fs) (sideBits w j fs))
    (nextNumeric w i j fs z)
  retire : Within FactorRetireMachine.run (retirementCost z.factor)
    (FactorRetireMachine.start z.factor) (FactorRetireMachine.finished z.factor)
  resume : Within TensorNextBoundaryMachine.run 1
    (retiredBoundary w (acc==bitAt f fs i j) fs i j z)
    (.active (load w (acc==bitAt f fs i j) fs (leftTail i fs) (leftTail j fs)))

set_option maxHeartbeats 650000 in
theorem iteration_input {w : ℕ} (hw : 3<2^w) (acc : Bool) (f : Factor) (fs : List Factor)
    (hF : width (f::fs)<2^w) (i j : Fin (width (f::fs))) :
    ∃ z, Iteration w acc f fs i.val j.val z := by
  obtain ⟨n,hn,z,hz,ha,hframe⟩ := TensorStreamHeadMachine.prepared_head_with_frame hw acc f fs hF i j
  let l := sideBits w i.val fs
  let r := sideBits w j.val fs
  let i' := leftTail i.val fs
  let j' := leftTail j.val fs
  let a := bitAt f fs i.val j.val
  let nextAcc := acc==a
  let src := TensorStreamMachine.prepared w fs
  let d := TensorNumericRearmMachine.narrowed z l r
  let c := nextNumeric w i.val j.val fs z
  have hs : width fs<2^w := (Nat.le_mul_of_pos_left _ (size_pos f)).trans_lt hF
  have hi : i'<2^w := (Nat.mod_lt _ (width_pos fs)).trans hs
  have hj : j'<2^w := (Nat.mod_lt _ (width_pos fs)).trans hs
  have hD : z.divisor=bits (w+1) (width fs) := ha.2.2.2.2
  obtain ⟨ht,hl,hr⟩ := TensorNumericRearmMachine.numeric_restart_stages hi hj nextAcc src z hframe hD
  have he : reusable (packRetired c (FactorRetireMachine.finished z.factor)) :=
    previous_head_reusable z _ _ l r a hframe ha.2.1
  have hslot := TensorNumericRearmMachine.restart_numeric z _ _ l r hframe
  have hx : c.rawL=l := hslot.2.2.2.1
  have hy : c.rawR=r := hslot.2.2.2.2.1
  have hand := TensorNextBoundaryMachine.handoff nextAcc src c.rawL c.rawR
    (TensorNextBoundaryMachine.packRetired c (FactorRetireMachine.finished z.factor)) he
  rw [hx,hy] at hand
  refine ⟨z,⟨⟨n,hn,hz⟩,ha,hframe,ht,hl,hr,MetadataStep.rearm _,physical_retirement z.factor a ha.2.1,?_⟩⟩
  exact ⟨1,le_rfl,hand⟩

/-- Every record incurs the head, exact physical trim, two route phases,
one metadata rearm and one finite handoff, apart from factor retirement. -/
def fixedCharge (w : ℕ) (f : Factor) : ℕ :=
  TensorStreamHeadMachine.price w f+TensorRemainderPairMachine.price w+
    (4*w+4)+(4*w+4)+1+1

inductive Prepared (w : ℕ) : Bool → List Factor → ℕ → ℕ → Bool → List ℕ → Prop where
  | nil (s : Bool) (i j : ℕ)
      (stop : Within TensorStreamHeadMachine.run 2 (load w s [] i j)
        (.exhausted s (bits w i) (bits w j) ⟨.exhausted,[],[],[]⟩)) :
        Prepared w s [] i j s []
  | cons (s : Bool) (f : Factor) (fs : List Factor) (i j : ℕ) (z : Body)
      (head : Iteration w s f fs i j z) {b : Bool} {costs : List ℕ}
      (tail : Prepared w (s==bitAt f fs i j) fs (leftTail i fs) (leftTail j fs) b costs) :
        Prepared w s (f::fs) i j b (retirementCost z.factor::costs)

/-- The actual staged trace is finite for every valid prepared factor
list. Each phase has an actual transition bound, and its next initial
state is precisely the previous stage's terminal frame. -/
theorem prepared_exists {w : ℕ} (hw : 3<2^w) (fs : List Factor) (hF : width fs<2^w)
    (s : Bool) (i j : Fin (width fs)) :
    ∃ b costs, Prepared w s fs i.val j.val b costs := by
  induction fs generalizing s with
  | nil =>
    exact ⟨s,[],Prepared.nil s i.val j.val ⟨2,le_rfl,TensorStreamHeadMachine.empty_input w s _ _⟩⟩
  | cons f fs ih =>
    have hTail : width fs<2^w := (Nat.le_mul_of_pos_left _ (size_pos f)).trans_lt hF
    obtain ⟨z,h⟩ := iteration_input hw s f fs hF i j
    let i' : Fin (width fs) := ⟨leftTail i.val fs,Nat.mod_lt _ (width_pos fs)⟩
    let j' : Fin (width fs) := ⟨leftTail j.val fs,Nat.mod_lt _ (width_pos fs)⟩
    obtain ⟨b,cs,hTailTrace⟩ := ih hTail (s==bitAt f fs i.val j.val) i' j'
    exact ⟨b,retirementCost z.factor::cs,Prepared.cons s f fs i.val j.val z h hTailTrace⟩

theorem source_bit_cons (w : ℕ) (f : Factor) (fs : List Factor) (i j : ℕ)
    (hF : width (f::fs)<2^w) (hi : i<width (f::fs)) (hj : j<width (f::fs)) :
    (binaryTensor w (f::fs) i j).1=
      (bitAt f fs i j==(binaryTensor w fs (leftTail i fs) (leftTail j fs)).1) := by
  have hTail : width fs<2^w := (Nat.le_mul_of_pos_left _ (size_pos f)).trans_lt hF
  have hI := pairAddress_spec (hi.trans hF) (width_pos fs) hTail
  have hJ := pairAddress_spec (hj.trans hF) (width_pos fs) hTail
  rw [binaryTensor.eq_2,hI,hJ]
  rfl

private theorem xnor_assoc (s a b : Bool) : ((s==a)==b) = (s==(a==b)) := by
  cases s <;> cases a <;> cases b <;> rfl

/-- The actual final Boolean is exactly the source binaryTensor sign
for arbitrary finite inputs, not merely for the sampled sizes. -/
theorem prepared_correct {w : ℕ} {s : Bool} {fs : List Factor} {i j : ℕ} {b : Bool} {costs : List ℕ}
    (h : Prepared w s fs i j b costs) (hF : width fs<2^w) (hi : i<width fs) (hj : j<width fs) :
    b=(s==(binaryTensor w fs i j).1) := by
  induction h with
  | nil s i j stop => cases s <;> rfl
  | cons s f fs i j z head tail ih =>
    have hTail : width fs<2^w := (Nat.le_mul_of_pos_left _ (size_pos f)).trans_lt hF
    have ht := ih hTail (Nat.mod_lt _ (width_pos fs)) (Nat.mod_lt _ (width_pos fs))
    rw [source_bit_cons w f fs i j hF hi hj,ht,xnor_assoc]

theorem ledger_length {w : ℕ} {s : Bool} {fs : List Factor} {i j : ℕ} {b : Bool} {costs : List ℕ}
    (h : Prepared w s fs i j b costs) : costs.length=fs.length := by
  induction h with
  | nil => rfl
  | cons s f fs i j z head tail ih => simp only [List.length_cons,ih]

def sumBudget (w : ℕ) (fs : List Factor) (costs : List ℕ) : ℕ :=
  2+(fs.map (fixedCharge w)).sum+costs.sum

theorem sumBudget_cons (w : ℕ) (f : Factor) (fs : List Factor) (n : ℕ) (ns : List ℕ) :
    sumBudget w (f::fs) (n::ns)=fixedCharge w f+n+sumBudget w fs ns := by
  simp only [sumBudget,List.map_cons,List.sum_cons]
  omega

/-- An actual complete prepared execution, measured by the component
step bounds with one explicit entry-retirement charge per record. -/
theorem prepared_source_sign {w : ℕ} (hw : 3<2^w) (fs : List Factor) (hF : width fs<2^w)
    (i j : Fin (width fs)) :
    ∃ costs, Prepared w true fs i.val j.val (binaryTensor w fs i.val j.val).1 costs ∧
      costs.length=fs.length := by
  obtain ⟨b,cs,h⟩ := prepared_exists hw fs hF true i j
  have hb := prepared_correct h hF i.isLt j.isLt
  have hb' : b=(binaryTensor w fs i.val j.val).1 := by simpa using hb
  exact ⟨cs,hb' ▸ h,ledger_length h⟩

/-- Choose the actually executed length certified by a bounded phase,
not a padded gate tally. -/
noncomputable def phaseClock {C : Type} {r : ℕ → C → C} {lim : ℕ} {x y : C}
    (h : Within r lim x y) : ℕ := Classical.choose h

theorem phase_clock_bound {C : Type} {r : ℕ → C → C} {lim : ℕ} {x y : C}
    (h : Within r lim x y) : phaseClock h≤lim := (Classical.choose_spec h).1

theorem phase_clock_executes {C : Type} {r : ℕ → C → C} {lim : ℕ} {x y : C}
    (h : Within r lim x y) : r (phaseClock h) x=y := (Classical.choose_spec h).2

noncomputable def iterationTicks {w : ℕ} {s : Bool} {f : Factor} {fs : List Factor}
    {i j : ℕ} {z : Body} (h : Iteration w s f fs i j z) : ℕ :=
  phaseClock h.head+phaseClock h.trim+phaseClock h.routeLeft+phaseClock h.routeRight+
    1+phaseClock h.retire+phaseClock h.resume

theorem iteration_ticks_bound {w : ℕ} {s : Bool} {f : Factor} {fs : List Factor}
    {i j : ℕ} {z : Body} (h : Iteration w s f fs i j z) :
    iterationTicks h≤fixedCharge w f+retirementCost z.factor := by
  have h1 := phase_clock_bound h.head
  have h2 := phase_clock_bound h.trim
  have h3 := phase_clock_bound h.routeLeft
  have h4 := phase_clock_bound h.routeRight
  have h5 := phase_clock_bound h.retire
  have h6 := phase_clock_bound h.resume
  unfold iterationTicks fixedCharge
  omega

/-- Explicit clock total for the staged controller. MetadataStep is
one finite control transition, while the six other phases contribute
their actual chosen execution lengths. -/
inductive Clocked (w : ℕ) : Bool → List Factor → ℕ → ℕ → Bool → ℕ → Prop where
  | nil (s : Bool) (i j : ℕ)
      (stop : Within TensorStreamHeadMachine.run 2 (load w s [] i j)
        (.exhausted s (bits w i) (bits w j) ⟨.exhausted,[],[],[]⟩)) :
        Clocked w s [] i j s (phaseClock stop)
  | cons (s : Bool) (f : Factor) (fs : List Factor) (i j : ℕ) (z : Body)
      (head : Iteration w s f fs i j z) {b : Bool} {ticks : ℕ}
      (tail : Clocked w (s==bitAt f fs i j) fs (leftTail i fs) (leftTail j fs) b ticks) :
        Clocked w s (f::fs) i j b (iterationTicks head+ticks)

theorem actual_clock_bound {w : ℕ} {s : Bool} {fs : List Factor} {i j : ℕ} {b : Bool} {costs : List ℕ}
    (h : Prepared w s fs i j b costs) : ∃ ticks≤sumBudget w fs costs, Clocked w s fs i j b ticks := by
  induction h with
  | nil s i j stop => exact ⟨phaseClock stop,phase_clock_bound stop,Clocked.nil s i j stop⟩
  | cons s f fs i j z head tail ih =>
    obtain ⟨n,hn,hc⟩ := ih
    have hb := Nat.add_le_add (iteration_ticks_bound head) hn
    refine ⟨iterationTicks head+n,?_,Clocked.cons s f fs i j z head hc⟩
    rw [sumBudget_cons]
    exact hb

theorem prepared_source_sign_clocked {w : ℕ} (hw : 3<2^w) (fs : List Factor)
    (hF : width fs<2^w) (i j : Fin (width fs)) :
    ∃ costs, ∃ ticks≤sumBudget w fs costs,
      costs.length=fs.length ∧ Clocked w true fs i.val j.val (binaryTensor w fs i.val j.val).1 ticks := by
  obtain ⟨cs,h,hl⟩ := prepared_source_sign hw fs hF i j
  obtain ⟨n,hn,he⟩ := actual_clock_bound h
  exact ⟨cs,n,hn,hl,he⟩

end Patience.Orders.Query.TensorPreparedTrace
