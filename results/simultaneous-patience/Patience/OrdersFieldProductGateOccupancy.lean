module
public import Patience.OrdersFieldProductGateDrainCorrect

/-! # ProductGate scratch is charged to its actual physical transitions -/
@[expose] public section
namespace Patience.Orders.Query.FieldProductGateDrainMachine

open Patience.Orders.FieldSearch

def fan (c : StackFanoutMachine.Config A) : ℕ := c.scratch.length+c.copyA.length+c.copyB.length

def stream (c : TernaryConvolutionStream.Config) : ℕ :=
  c.word.length+c.count.length+c.backward.length+c.forward.length

def convolution (c : TernaryConvolutionInput.Config) : ℕ :=
  stream c.left+stream c.right+c.output.length

def accumulator (c : TernaryConvolutionMachine.Config) : ℕ := c.xs.length+c.ys.length+c.output.length

def lookup (c : TernaryLookupMachine.Config) : ℕ := c.work.length+c.output.length

def occupancy (c : ProductGateMachine.Config) : ℕ :=
  fan c.u+fan c.v+fan c.index+c.conv.left.backward.length+c.conv.left.forward.length+
    c.conv.right.backward.length+c.conv.right.forward.length+c.conv.output.length+lookup c.lookup+c.out.length

theorem inventory_cost (c : ProductGateMachine.Config) : costFor inventory c=occupancy c+17 := by
  simp only [costFor,inventory,get,Symbol,occupancy,fan,lookup]
  omega

theorem fan_step (c : StackFanoutMachine.Config A) :
    fan (StackFanoutMachine.step c) ≤ fan c+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [StackFanoutMachine.step,hp]
  all_goals try split
  all_goals simp_all [fan]
  all_goals omega

theorem stream_step (c : TernaryConvolutionStream.Config) :
    stream (TernaryConvolutionStream.step c) ≤ stream c+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [TernaryConvolutionStream.step,hp]
  all_goals try split
  all_goals simp_all [stream]
  all_goals omega

theorem accumulator_step (c : TernaryConvolutionMachine.Config) :
    accumulator (TernaryConvolutionMachine.step c) ≤ accumulator c+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [TernaryConvolutionMachine.step,hp]
  all_goals try split
  all_goals simp_all [accumulator]
  all_goals omega

theorem convolution_step (c : TernaryConvolutionInput.Config) :
    convolution (TernaryConvolutionInput.step c) ≤ convolution c+1 := by
  have hl := stream_step c.left
  have hr := stream_step c.right
  have ha := accumulator_step (TernaryConvolutionInput.accView c)
  generalize hp : c.stage=p
  cases p <;> simp only [TernaryConvolutionInput.step,hp]
  all_goals try split
  all_goals simp_all [convolution,stream,accumulator,TernaryConvolutionInput.accView]
  all_goals omega

theorem lookup_step (c : TernaryLookupMachine.Config) :
    lookup (TernaryLookupMachine.step c) ≤ lookup c+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [TernaryLookupMachine.step,hp]
  all_goals try split
  all_goals simp_all [lookup]
  all_goals omega

theorem convolution_alias_step (c : ProductGateMachine.Config) :
    occupancy (ProductGateMachine.convolutionWrite c (TernaryConvolutionInput.step
      (ProductGateMachine.convolutionView c))) ≤ occupancy c+1 := by
  have h := convolution_step (ProductGateMachine.convolutionView c)
  simp only [occupancy,fan,convolution,stream,ProductGateMachine.convolutionWrite,
    ProductGateMachine.convolutionView,lookup] at *
  omega

theorem lookup_alias_step (c : ProductGateMachine.Config) :
    occupancy (ProductGateMachine.lookupWrite c (TernaryLookupMachine.step
      (ProductGateMachine.lookupView c))) ≤ occupancy c+1 := by
  have h := lookup_step (ProductGateMachine.lookupView c)
  simp only [occupancy,fan,lookup,ProductGateMachine.lookupWrite,ProductGateMachine.lookupView] at *
  omega

set_option maxHeartbeats 1000000 in
theorem product_gate_occupancy_step (c : ProductGateMachine.Config) :
    occupancy (ProductGateMachine.step c) ≤ occupancy c+1 := by
  have hu := fan_step c.u
  have hv := fan_step c.v
  have hi := fan_step c.index
  have hc := convolution_alias_step c
  have hl := lookup_alias_step c
  generalize hp : c.phase=p
  cases p <;> simp only [ProductGateMachine.step,hp]
  all_goals try split
  all_goals try exact hc
  all_goals try exact hl
  all_goals simp_all [occupancy,fan,lookup]
  all_goals omega

theorem product_gate_occupancy_run (n : ℕ) (c : ProductGateMachine.Config) :
    occupancy (ProductGateMachine.run n c) ≤ occupancy c+n := by
  induction n generalizing c with
  | zero => simp only [ProductGateMachine.run,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    rw [ProductGateMachine.run]
    have h := ih (ProductGateMachine.step c)
    have hs := product_gate_occupancy_step c
    omega

theorem product_gate_start_occupancy (w u v : List K) (i : List Unit) :
    occupancy (ProductGateMachine.start w u v i)=0 := rfl

/-- Cleanup of the 17 real internal scratch/output banks is paid by the
actual preceding ProductGate steps plus 17 empty-bank observations.
The four potentially caller-owned persistent sources are preserved. -/
theorem gate_cleanup_after_run (n : ℕ) (w u v : List K) (i : List Unit) :
    let c := ProductGateMachine.run n (ProductGateMachine.start w u v i)
    ∃ k≤n+17, run k (start c)=⟨none,eraseFor inventory c⟩ ∧
      (∀ b : Bank, get b (eraseFor inventory c)=[]) ∧ persistent (eraseFor inventory c)=persistent c := by
  let c := ProductGateMachine.run n (ProductGateMachine.start w u v i)
  have h := product_gate_occupancy_run n (ProductGateMachine.start w u v i)
  rw [product_gate_start_occupancy,Nat.zero_add] at h
  exact ⟨costFor inventory c,by rw [inventory_cost]; exact Nat.add_le_add_right h 17,
    (gate_drain c).1,(gate_drain c).2.1,erase_preserves_persistent inventory c⟩

end Patience.Orders.Query.FieldProductGateDrainMachine
