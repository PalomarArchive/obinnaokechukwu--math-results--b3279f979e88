module
public import Patience.OrdersPaleyDecoderDrainCorrect

/-! # Decoder cleanup charged against its real preceding steps -/
@[expose] public section
namespace Patience.Orders.Query.PaleyDecoderDrainMachine
open Patience.Orders.Binary

def innerOccupancy (c : ConditionalMachine.Config) : ℕ :=
  c.input.length+c.original.length+c.difference.length+c.output.length

def divisionOccupancy (c : DivisionMachine.Config) : ℕ :=
  c.dividend.length+c.divisor.length+c.quotient.length+c.remainder.length+
    c.saved.length+c.packet.length+innerOccupancy c.sub

def occupancy (c : PaleyAddressDecodeMachine.Config) : ℕ :=
  c.input.length+c.count.length+divisionOccupancy c.div+c.work.length+c.out.length

theorem inventory_cost (c : PaleyAddressDecodeMachine.Config) :
    costFor inventory c=occupancy c+14 := by
  simp only [costFor,inventory,get,Symbol,occupancy,divisionOccupancy,innerOccupancy]
  omega

theorem inner_occupancy_step (c : ConditionalMachine.Config) :
    innerOccupancy (ConditionalMachine.step c) ≤ innerOccupancy c+1 := by
  generalize hp : c.pc=p
  cases p <;> simp only [ConditionalMachine.step,hp]
  all_goals try split
  all_goals simp_all [innerOccupancy]
  all_goals omega

theorem division_occupancy_step (c : DivisionMachine.Config) :
    divisionOccupancy (DivisionMachine.step c) ≤ divisionOccupancy c+1 := by
  have hi := inner_occupancy_step c.sub
  generalize hp : c.pc=p
  cases p <;> simp only [DivisionMachine.step,hp]
  all_goals try split
  all_goals simp_all [divisionOccupancy,innerOccupancy]
  all_goals omega

theorem decoder_occupancy_step (c : PaleyAddressDecodeMachine.Config) :
    occupancy (PaleyAddressDecodeMachine.step c) ≤ occupancy c+1 := by
  have hd := division_occupancy_step c.div
  generalize hp : c.phase=p
  cases p <;> simp only [PaleyAddressDecodeMachine.step,hp]
  all_goals try split
  all_goals simp_all [occupancy,divisionOccupancy]
  all_goals omega

theorem decoder_occupancy_run (n : ℕ) (c : PaleyAddressDecodeMachine.Config) :
    occupancy (PaleyAddressDecodeMachine.run n c) ≤ occupancy c+n := by
  induction n generalizing c with
  | zero => simp only [PaleyAddressDecodeMachine.run,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    rw [PaleyAddressDecodeMachine.run]
    have h := ih (PaleyAddressDecodeMachine.step c)
    have hs := decoder_occupancy_step c
    omega

theorem decoder_start_occupancy (xs : List Bool) (ds : List Unit) :
    occupancy (PaleyAddressDecodeMachine.start xs ds)=xs.length+ds.length := by
  simp [occupancy,divisionOccupancy,innerOccupancy,PaleyAddressDecodeMachine.start,
    DivisionMachine.start,DivisionMachine.cleanInner]

/-- A complete physical cleanup of any actually executed standalone
decoder run takes at most the number of initial symbols, plus its real
preceding steps, plus the 14 finite bank-boundary observations. -/
theorem cleanup_after_decoder_run (n : ℕ) (xs : List Bool) (ds : List Unit) :
    ∃ k ≤ xs.length+ds.length+n+14,
      let c := PaleyAddressDecodeMachine.run n (PaleyAddressDecodeMachine.start xs ds)
      run k (start c)=⟨none,eraseFor inventory c⟩ ∧ (∀ b : Bank, get b (eraseFor inventory c)=[]) := by
  let c := PaleyAddressDecodeMachine.run n (PaleyAddressDecodeMachine.start xs ds)
  have h := decoder_occupancy_run n (PaleyAddressDecodeMachine.start xs ds)
  rw [decoder_start_occupancy] at h
  exact ⟨costFor inventory c,by rw [inventory_cost]; exact Nat.add_le_add_right h 14,
    (decoder_drain c).1,(decoder_drain c).2.1⟩

end Patience.Orders.Query.PaleyDecoderDrainMachine
