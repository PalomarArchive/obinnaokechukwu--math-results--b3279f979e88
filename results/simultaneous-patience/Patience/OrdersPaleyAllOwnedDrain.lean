module
public import Patience.OrdersFullFieldOwnedEmpty
public import Patience.OrdersFullFieldOwnedBudget
public import Patience.OrdersPaleyOuterOccupancy

/-! # Root-field and outer-owner cleanup of the actual Paley query frame

The FullField cleaner acts on the stored field component, not its
temporary borrowed fieldView. The outer cleaner then owns both
decoders, fanout and output. They hold the three externally shared
field operands and are visited once here, not erased through two views.
-/
@[expose] public section
namespace Patience.Orders.Query.PaleyAllOwnedDrainMachine

inductive Phase where
  | field (sub : FullFieldOwnedDrainMachine.Phase)
  | outer (sub : PaleyOuterDrainMachine.Phase)
  | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Option (Sum FullFieldOwnedDrainMachine.Phase PaleyOuterDrainMachine.Phase)
  | .field p => some (.inl p)
  | .outer p => some (.inr p)
  | .done => none

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode])

structure Config where
  phase : Phase
  body : DecodedPaleyQueryMachine.Config
deriving DecidableEq, Repr

abbrev Control := Phase × DecodedPaleyQueryMachine.Control

def control (c : Config) : Control := ⟨c.phase,DecodedPaleyQueryMachine.control c.body⟩

def placeField (host : DecodedPaleyQueryMachine.Config) (z : FullFieldOwnedDrainMachine.Config) : Config :=
  ⟨.field z.phase,{host with field := z.body}⟩

def placeOuter (z : PaleyOuterDrainMachine.Config) : Config := ⟨.outer z.phase,z.body⟩

def step (c : Config) : Config :=
  match c.phase with
  | .field .done => placeOuter (PaleyOuterDrainMachine.start c.body)
  | .field p => placeField c.body (FullFieldOwnedDrainMachine.step ⟨p,c.body.field⟩)
  | .outer .done => {c with phase := .done}
  | .outer p => placeOuter (PaleyOuterDrainMachine.step ⟨p,c.body⟩)
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (c : DecodedPaleyQueryMachine.Config) : Config :=
  placeField c (FullFieldOwnedDrainMachine.start c.field)

def fieldCleaned (c : DecodedPaleyQueryMachine.Config) : DecodedPaleyQueryMachine.Config :=
  {c with field := FullFieldOwnedDrainMachine.cleaned c.field}

def cleaned (c : DecodedPaleyQueryMachine.Config) : DecodedPaleyQueryMachine.Config :=
  PaleyOuterDrainMachine.cleaned (fieldCleaned c)

def occupancy (c : DecodedPaleyQueryMachine.Config) : ℕ :=
  FullFieldOwnedDrainMachine.occupancy c.field+PaleyOuterDrainMachine.actualOuterOccupancy c

theorem field_done (n : ℕ) (z : FullFieldOwnedDrainMachine.Config) (h : z.phase=.done) :
    FullFieldOwnedDrainMachine.run n z=z := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [FullFieldOwnedDrainMachine.run,FullFieldOwnedDrainMachine.step,h] using ih

theorem outer_done (n : ℕ) (z : PaleyOuterDrainMachine.Config) (h : z.phase=.done) :
    PaleyOuterDrainMachine.run n z=z := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [PaleyOuterDrainMachine.run,PaleyOuterDrainMachine.step,h] using ih

/-- Lift any of the nine exact FullField phase runs into the original
Paley frame; the actual owner of the alias operands stays outside. -/
theorem lift_field (n : ℕ) (host : DecodedPaleyQueryMachine.Config)
    (z q : FullFieldOwnedDrainMachine.Config) (h : FullFieldOwnedDrainMachine.run n z=q) :
    ∃ k≤n, run k (placeField host z)=placeField host q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg (placeField host) h⟩
  | succ n ih =>
    by_cases hp : z.phase=.done
    · exact ⟨0,Nat.zero_le _,congrArg (placeField host) ((field_done (n+1) z hp).symm.trans h)⟩
    · obtain ⟨k,hk,e⟩ := ih (FullFieldOwnedDrainMachine.step z) h
      have he : step (placeField host z)=placeField host (FullFieldOwnedDrainMachine.step z) := by
        rcases z with ⟨p,b⟩
        cases p <;> first | rfl | exact False.elim (hp rfl)
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

theorem lift_outer (n : ℕ) (z q : PaleyOuterDrainMachine.Config)
    (h : PaleyOuterDrainMachine.run n z=q) :
    ∃ k≤n, run k (placeOuter z)=placeOuter q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg placeOuter h⟩
  | succ n ih =>
    by_cases hp : z.phase=.done
    · exact ⟨0,Nat.zero_le _,congrArg placeOuter ((outer_done (n+1) z hp).symm.trans h)⟩
    · obtain ⟨k,hk,e⟩ := ih (PaleyOuterDrainMachine.step z) h
      have he : step (placeOuter z)=placeOuter (PaleyOuterDrainMachine.step z) := by
        rcases z with ⟨p,b⟩
        cases p <;> first | rfl | exact False.elim (hp rfl)
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

theorem field_to_outer (c : DecodedPaleyQueryMachine.Config) :
    run 1 (placeField c ⟨.done,FullFieldOwnedDrainMachine.cleaned c.field⟩)=
      placeOuter (PaleyOuterDrainMachine.start (fieldCleaned c)) := rfl

theorem outer_occupancy_frame (c : DecodedPaleyQueryMachine.Config) :
    PaleyOuterDrainMachine.actualOuterOccupancy (fieldCleaned c)=
      PaleyOuterDrainMachine.actualOuterOccupancy c := by
  simp only [fieldCleaned,PaleyOuterDrainMachine.actualOuterOccupancy]

set_option maxHeartbeats 650000 in
theorem outer_stage (c : DecodedPaleyQueryMachine.Config) :
    ∃ n≤PaleyOuterDrainMachine.actualOuterOccupancy c+34,
      run n (placeOuter (PaleyOuterDrainMachine.start (fieldCleaned c)))=⟨.done,cleaned c⟩ := by
  let d := fieldCleaned c
  obtain ⟨n,hn,h⟩ := PaleyOuterDrainMachine.drain_outer d
  rw [PaleyOuterDrainMachine.price_exact,outer_occupancy_frame] at hn
  obtain ⟨k,hk,e⟩ := lift_outer n _ _ h
  have ht : run 1 (placeOuter ⟨.done,cleaned c⟩)=⟨.done,cleaned c⟩ := rfl
  refine ⟨k+1,by omega,?_⟩
  change run (k+1) (placeOuter (PaleyOuterDrainMachine.start d))=_
  rw [run_add k 1,e]
  exact ht

theorem all_stage_budget (c : DecodedPaleyQueryMachine.Config) :
    FullFieldOwnedDrainMachine.squareStages c.field+FullFieldOwnedDrainMachine.modulusStages c.field+
      (FullFieldComparisonDrainMachine.occupancy c.field+9)+1+
      (PaleyOuterDrainMachine.actualOuterOccupancy c+34)=occupancy c+152 := by
  rw [FullFieldOwnedDrainMachine.full_field_stage_budget]
  unfold occupancy
  omega

end Patience.Orders.Query.PaleyAllOwnedDrainMachine
