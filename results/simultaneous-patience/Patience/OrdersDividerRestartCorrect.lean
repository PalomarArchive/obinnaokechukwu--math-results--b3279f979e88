module
public import Patience.OrdersDividerRestart

/-! # Ten actual divider-bank drains and exact metadata-only restart -/
@[expose] public section
namespace Patience.Orders.Query.DividerRestartMachine

open Patience.Orders.Binary
open PaleyDecoderDrainMachine (get set next costFor eraseFor)

def nextBank (b : Bank) : Bank := (next b).getD .work

theorem next_real (b : Bank) (hb : b∈inventory) : next b=some (nextBank b) := by
  cases b <;> simp_all [inventory,next,nextBank]

theorem view_set_real (b : Bank) (hb : b∈inventory) (c : DivisionMachine.Config)
    (xs : List (PaleyDecoderDrainMachine.Symbol b)) :
    view (set b (view c) xs).div=set b (view c) xs := by
  cases b <;> first | rfl | simp_all [inventory]

theorem step_pop (b : Bank) (hb : b∈inventory) (c : DivisionMachine.Config)
    (x : PaleyDecoderDrainMachine.Symbol b) (xs : List (PaleyDecoderDrainMachine.Symbol b))
    (h : get b (view c)=x::xs) :
    step ⟨.bank b,c⟩=⟨.bank b,(set b (view c) xs).div⟩ := by
  cases b <;> first | simp_all [inventory,step,PaleyDecoderDrainMachine.step]

theorem step_empty (b : Bank) (hb : b∈inventory) (c : DivisionMachine.Config)
    (h : get b (view c)=[]) : step ⟨.bank b,c⟩=⟨.bank (nextBank b),c⟩ := by
  cases b <;> first | simp_all [inventory,step,PaleyDecoderDrainMachine.step,nextBank,next,view]

theorem one_bank (b : Bank) (hb : b∈inventory) (c : DivisionMachine.Config)
    (xs : List (PaleyDecoderDrainMachine.Symbol b)) (h : get b (view c)=xs) :
    run (xs.length+1) ⟨.bank b,c⟩=⟨.bank (nextBank b),(set b (view c) []).div⟩ := by
  induction xs generalizing c with
  | nil =>
    have es : set b (view c) []=view c := by rw [←h,PaleyDecoderDrainMachine.set_get_self]
    rw [es]
    exact step_empty b hb c h
  | cons x xs ih =>
    have hs := step_pop b hb c x xs h
    have hh : get b (view (set b (view c) xs).div)=xs := by
      rw [view_set_real b hb,PaleyDecoderDrainMachine.get_set_self]
    have e := ih (set b (view c) xs).div hh
    rw [view_set_real b hb,PaleyDecoderDrainMachine.set_set_self] at e
    rw [List.length_cons]
    change run (xs.length+1) (step ⟨.bank b,c⟩)=_
    rw [hs,e]

theorem run_segment (bs : List Bank) (b : Bank) (c : DivisionMachine.Config)
    (hown : ∀ q∈bs, q∈inventory) (hn : bs.Nodup) (hs : labels (some .work) (some b) bs) :
    run (costFor bs (view c)) ⟨.bank b,c⟩=⟨.bank .work,(eraseFor bs (view c)).div⟩ := by
  induction bs generalizing b c with
  | nil =>
    have he : b=.work := Option.some.inj hs
    subst b
    rfl
  | cons a bs ih =>
    obtain ⟨he,ht⟩ := hs
    have hb : b=a := Option.some.inj he
    subst b
    have ha := hown a List.mem_cons_self
    have ho : ∀ q∈bs, q∈inventory := fun q hq => hown q (List.mem_cons_of_mem _ hq)
    obtain ⟨hN,hNs⟩ := List.nodup_cons.mp hn
    rw [next_real a ha] at ht
    let d := (set a (view c) []).div
    have h0 : view d=set a (view c) [] := view_set_real a ha c []
    have e := ih (nextBank a) d ho hNs ht
    rw [h0,PaleyDecoderDrainMachine.cost_other bs a hN] at e
    have e1 := one_bank a ha c (get a (view c)) rfl
    simp only [costFor,eraseFor]
    rw [run_add ((get a (view c)).length+1),e1,e]

theorem physical_drain (c : DivisionMachine.Config) :
    run (price c) (start c)=⟨.bank .work,drained c⟩ :=
  run_segment inventory .dividend c (fun _ h => h) inventory_unique inventory_schedule

/-- The existing divider's ten physical banks are emptied one bit at a
time before its finite phase registers are set back to genuine start. -/
theorem physical_restart (c : DivisionMachine.Config) :
    run (price c+1) (start c)=⟨.done,DivisionMachine.start [] []⟩ := by
  rw [run_add (price c) 1,physical_drain]
  change (⟨.done,resetControl (drained c)⟩ : Config)=_
  rw [initialized_drained]

theorem previous_occupancy (n : ℕ) (c : DivisionMachine.Config) :
    PaleyDecoderDrainMachine.divisionOccupancy (DivisionMachine.run n c) ≤
      PaleyDecoderDrainMachine.divisionOccupancy c+n := by
  induction n generalizing c with
  | zero => simp only [DivisionMachine.run,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    rw [DivisionMachine.run]
    have h := ih (DivisionMachine.step c)
    have hs := PaleyDecoderDrainMachine.division_occupancy_step c
    omega

theorem previous_divider_restart (n : ℕ) (x d : List Bool) :
    let c := DivisionMachine.run n (DivisionMachine.start x d)
    ∃ k≤x.length+d.length+n+11, run k (start c)=⟨.done,DivisionMachine.start [] []⟩ := by
  let c := DivisionMachine.run n (DivisionMachine.start x d)
  have he : PaleyDecoderDrainMachine.divisionOccupancy (DivisionMachine.start x d)=x.length+d.length := by
    simp [DivisionMachine.start,DivisionMachine.cleanInner,PaleyDecoderDrainMachine.divisionOccupancy,
      PaleyDecoderDrainMachine.innerOccupancy]
  have h := previous_occupancy n (DivisionMachine.start x d)
  rw [he] at h
  refine ⟨price c+1,?_,physical_restart c⟩
  rw [price_exact]
  change PaleyDecoderDrainMachine.divisionOccupancy (DivisionMachine.run n (DivisionMachine.start x d))+10+1≤x.length+d.length+n+11
  omega

end Patience.Orders.Query.DividerRestartMachine
