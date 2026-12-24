module
public import Patience.OrdersFullFieldComparisonDrainCorrect

/-! # Actual prior FullField steps pay for comparison cleanup
The difference-result bank is also the square test's x bank. Along
that chain we track the exact owned word through the lookup, root
gate/scan, and two selectors. Nothing from the modulus or remaining
square internal scratch is counted here.
-/
@[expose] public section
namespace Patience.Orders.Query.FullFieldComparisonDrainMachine

open Patience.Orders.FieldSearch

theorem lookup_word_step (c : TernaryLookupMachine.Config) :
    (TernaryLookupMachine.step c).word.length ≤ c.word.length+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [TernaryLookupMachine.step,hp]
  all_goals try split
  all_goals simp_all
  omega

theorem root_gate_word_step (c : RootGateMachine.Config) :
    (RootGateMachine.step c).lookup.word.length ≤ c.lookup.word.length+1 := by
  have h := lookup_word_step (RootGateMachine.lookupView c)
  generalize hp : c.phase=p
  cases p <;> simp only [RootGateMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp_all [RootGateMachine.lookupView,RootGateMachine.lookupWrite,RootGateMachine.convWrite]
  split <;> simp

theorem root_scan_word_step (c : RootScanMachine.Config) :
    (RootScanMachine.step c).gate.lookup.word.length ≤ c.gate.lookup.word.length+1 := by
  have h := root_gate_word_step (RootScanMachine.gateView c)
  generalize hp : c.phase=p
  cases p <;> simp only [RootScanMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp_all [RootScanMachine.gateView,RootScanMachine.gateWrite,RootScanMachine.restart]
  all_goals first
    | omega
    | cases ‹RootScanMachine.Residual› <;> simp [RootScanMachine.setResidual]

theorem witness_word_step (c : SquareWitnessSelector.Config) :
    (SquareWitnessSelector.step c).scan.gate.lookup.word.length ≤ c.scan.gate.lookup.word.length+1 := by
  have h := root_scan_word_step c.scan
  generalize hp : c.phase=p
  cases p <;> simp only [SquareWitnessSelector.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp_all [SquareWitnessSelector.setY,SquareWitnessSelector.setCandidate,
    SquareWitnessSelector.iterWrite,SquareWitnessSelector.restart]

theorem square_word_step (c : SquareOuterMachine.Config) :
    (FullFieldMachine.squareX (SquareOuterMachine.step c)).length ≤ (FullFieldMachine.squareX c).length+1 := by
  have h := witness_word_step c.inner
  generalize hp : c.phase=p
  cases p <;> simp only [SquareOuterMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp_all [FullFieldMachine.squareX,SquareOuterMachine.setCandidate,SquareOuterMachine.setModulus,
    SquareOuterMachine.setWitness,SquareOuterMachine.iterWrite,SquareOuterMachine.restart,
    SquareWitnessSelector.setY,SquareWitnessSelector.setCandidate,SquareWitnessSelector.restart]

def sameScratch (c : TernarySameMachine.Config) : ℕ := c.saveL.length+c.saveR.length+c.out.length

def differenceScratch (c : TernaryDifferenceMachine.Config) : ℕ :=
  c.saveL.length+c.saveR.length+c.saveD.length+c.output.length

theorem same_scratch_step (c : TernarySameMachine.Config) :
    sameScratch (TernarySameMachine.step c) ≤ sameScratch c+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [TernarySameMachine.step,hp]
  all_goals try split
  all_goals simp_all [sameScratch]
  all_goals omega

theorem difference_scratch_step (c : TernaryDifferenceMachine.Config) :
    differenceScratch (TernaryDifferenceMachine.step c) ≤ differenceScratch c+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [TernaryDifferenceMachine.step,hp]
  all_goals try split
  all_goals simp_all [differenceScratch]
  all_goals omega

theorem comparison_occupancy_step (c : FullFieldMachine.Config) :
    occupancy (FullFieldMachine.step c) ≤ occupancy c+1 := by
  have hs := same_scratch_step (FullFieldMachine.sameView c)
  have hd := difference_scratch_step c.dif
  have hx := square_word_step (FullFieldMachine.squareView c)
  generalize hp : c.phase=p
  cases p <;> simp only [FullFieldMachine.step,hp]
  all_goals try split
  all_goals try split
  all_goals simp_all [occupancy,sameScratch,differenceScratch,FullFieldMachine.sameView,
    FullFieldMachine.sameWrite,FullFieldMachine.squareWrite,FullFieldMachine.squareView,FullFieldMachine.setSquareX,
    FullFieldMachine.squareX,SquareOuterMachine.setModulus]
  all_goals omega

theorem comparison_occupancy_run (n : ℕ) (c : FullFieldMachine.Config) :
    occupancy (FullFieldMachine.run n c) ≤ occupancy c+n := by
  induction n generalizing c with
  | zero => simp only [FullFieldMachine.run,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    rw [FullFieldMachine.run]
    have h := ih (FullFieldMachine.step c)
    have hs := comparison_occupancy_step c
    omega

theorem comparison_start_occupancy (ds : List Unit) (x y : Option (List K)) :
    occupancy (FullFieldMachine.start ds x y)=0 := rfl

theorem comparison_cleanup_after_run (n : ℕ) (ds : List Unit) (x y : Option (List K)) :
    let c := FullFieldMachine.run n (FullFieldMachine.start ds x y)
    ∃ k≤n+8, run k (start c)=⟨none,eraseFor inventory c⟩ ∧
      (∀ b : Bank, get b (eraseFor inventory c)=[]) ∧ borrowed (eraseFor inventory c)=borrowed c := by
  let c := FullFieldMachine.run n (FullFieldMachine.start ds x y)
  have h := comparison_occupancy_run n (FullFieldMachine.start ds x y)
  rw [comparison_start_occupancy,Nat.zero_add] at h
  exact ⟨costFor inventory c,by rw [inventory_cost]; exact Nat.add_le_add_right h 8,
    (comparison_drain c).1,(comparison_drain c).2.1,erase_preserves_borrowed inventory c⟩

end Patience.Orders.Query.FullFieldComparisonDrainMachine
