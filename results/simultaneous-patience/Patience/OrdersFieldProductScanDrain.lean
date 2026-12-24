module
public import Patience.OrdersFieldProductScanBanksCorrect

/-! # Actual nested ProductScan cleanup
The child ProductGate's 17 owned scratch banks and the seven enclosing
ProductScan owner paths are the very same physical banks previously
used by evaluation. The delegated gate's logical index is not a
second bank: its source is the enclosing index.copyA owner.
-/
@[expose] public section
namespace Patience.Orders.Query.FieldProductScanDrainMachine

open Patience.Orders.FieldSearch

inductive Phase where
  | gate (label : Option FieldProductGateDrainMachine.Bank)
  | localBanks (label : Option FieldProductScanBankMachine.Bank)
  | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Option (Sum (Option FieldProductGateDrainMachine.Bank)
    (Option FieldProductScanBankMachine.Bank))
  | .gate b => some (.inl b)
  | .localBanks b => some (.inr b)
  | .done => none

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro x y h; cases x <;> cases y <;> simp_all [phaseCode])

structure Config where
  phase : Phase
  body : ProductScanMachine.Config
deriving DecidableEq, Repr

abbrev Control := Phase × ProductScanMachine.Control

def control (c : Config) : Control := ⟨c.phase,ProductScanMachine.control c.body⟩

def placeGate (host : ProductScanMachine.Config) (child : FieldProductGateDrainMachine.Config) : Config :=
  ⟨.gate child.current,{host with gate := child.body}⟩

def placeLocal (child : FieldProductScanBankMachine.Config) : Config := ⟨.localBanks child.current,child.body⟩

def step (c : Config) : Config :=
  match c.phase with
  | .gate none => {c with phase := .localBanks (some .indexSource)}
  | .gate (some b) => placeGate c.body (FieldProductGateDrainMachine.step ⟨some b,c.body.gate⟩)
  | .localBanks none => {c with phase := .done}
  | .localBanks (some b) => placeLocal (FieldProductScanBankMachine.step ⟨some b,c.body⟩)
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (c : ProductScanMachine.Config) : Config := placeGate c (FieldProductGateDrainMachine.start c.gate)

def gateCleaned (c : ProductScanMachine.Config) : ProductScanMachine.Config :=
  {c with gate := FieldProductGateDrainMachine.eraseFor FieldProductGateDrainMachine.inventory c.gate}

def cleaned (c : ProductScanMachine.Config) : ProductScanMachine.Config :=
  FieldProductScanBankMachine.eraseFor FieldProductScanBankMachine.inventory (gateCleaned c)

def occupancy (c : ProductScanMachine.Config) : ℕ :=
  FieldProductGateDrainMachine.occupancy c.gate+FieldProductScanBankMachine.localOccupancy c

theorem gate_lift (n : ℕ) (host : ProductScanMachine.Config)
    (z q : FieldProductGateDrainMachine.Config) (h : FieldProductGateDrainMachine.run n z=q) :
    ∃ k≤n, run k (placeGate host z)=placeGate host q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg (placeGate host) h⟩
  | succ n ih =>
    cases hz : z.current with
    | none =>
      have ht : ∀ j, FieldProductGateDrainMachine.run j z=z := by
        intro j
        induction j with
        | zero => rfl
        | succ j hj => simpa only [FieldProductGateDrainMachine.run,FieldProductGateDrainMachine.step,hz] using hj
      exact ⟨0,Nat.zero_le _,congrArg (placeGate host) ((ht (n+1)).symm.trans h)⟩
    | some b =>
      obtain ⟨k,hk,e⟩ := ih (FieldProductGateDrainMachine.step z) h
      have he : step (placeGate host z)=placeGate host (FieldProductGateDrainMachine.step z) := by
        cases z
        cases hz
        rfl
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

theorem local_lift (n : ℕ) (z q : FieldProductScanBankMachine.Config)
    (h : FieldProductScanBankMachine.run n z=q) :
    ∃ k≤n, run k (placeLocal z)=placeLocal q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg placeLocal h⟩
  | succ n ih =>
    cases hz : z.current with
    | none =>
      have ht : ∀ j, FieldProductScanBankMachine.run j z=z := by
        intro j
        induction j with
        | zero => rfl
        | succ j hj => simpa only [FieldProductScanBankMachine.run,FieldProductScanBankMachine.step,hz] using hj
      exact ⟨0,Nat.zero_le _,congrArg placeLocal ((ht (n+1)).symm.trans h)⟩
    | some b =>
      obtain ⟨k,hk,e⟩ := ih (FieldProductScanBankMachine.step z) h
      have he : step (placeLocal z)=placeLocal (FieldProductScanBankMachine.step z) := by
        cases z
        cases hz
        rfl
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

set_option maxHeartbeats 550000 in
theorem gate_to_local (c : ProductScanMachine.Config) :
    ∃ n≤FieldProductGateDrainMachine.occupancy c.gate+18,
      run n (start c)=placeLocal (FieldProductScanBankMachine.start (gateCleaned c)) := by
  let g := FieldProductGateDrainMachine.start c.gate
  let d := gateCleaned c
  let q : FieldProductGateDrainMachine.Config := ⟨none,d.gate⟩
  have hg : FieldProductGateDrainMachine.run (FieldProductGateDrainMachine.costFor
      FieldProductGateDrainMachine.inventory c.gate) g=q := (FieldProductGateDrainMachine.gate_drain c.gate).1
  obtain ⟨n,hn,h0⟩ := gate_lift _ c g q hg
  have h1 : run 1 (placeGate c q)=placeLocal (FieldProductScanBankMachine.start d) := rfl
  rw [FieldProductGateDrainMachine.inventory_cost] at hn
  refine ⟨n+1,by omega,?_⟩
  change run (n+1) (placeGate c g)=_
  rw [run_add n 1,h0,h1]

set_option maxHeartbeats 550000 in
theorem local_to_done (c : ProductScanMachine.Config) :
    ∃ m≤FieldProductScanBankMachine.localOccupancy c+8,
      run m (placeLocal (FieldProductScanBankMachine.start c)) =
        ⟨.done,FieldProductScanBankMachine.eraseFor FieldProductScanBankMachine.inventory c⟩ := by
  let after : FieldProductScanBankMachine.Config :=
    ⟨none,FieldProductScanBankMachine.eraseFor FieldProductScanBankMachine.inventory c⟩
  have hb : FieldProductScanBankMachine.run (FieldProductScanBankMachine.costFor
      FieldProductScanBankMachine.inventory c) (FieldProductScanBankMachine.start c)=after :=
    (FieldProductScanBankMachine.bank_drain c).1
  obtain ⟨m,hm,h2⟩ := local_lift _ _ after hb
  have h3 : run 1 (placeLocal after)=
      ⟨.done,FieldProductScanBankMachine.eraseFor FieldProductScanBankMachine.inventory c⟩ := rfl
  rw [FieldProductScanBankMachine.inventory_cost] at hm
  refine ⟨m+1,by omega,?_⟩
  rw [run_add m 1,h2,h3]

theorem local_occupancy_gateCleaned (c : ProductScanMachine.Config) :
    FieldProductScanBankMachine.localOccupancy (gateCleaned c)=FieldProductScanBankMachine.localOccupancy c := by
  simp only [FieldProductScanBankMachine.localOccupancy,gateCleaned]

set_option maxHeartbeats 800000 in
theorem cleaned_empty (c : ProductScanMachine.Config) :
    (∀ b : FieldProductGateDrainMachine.Bank, FieldProductGateDrainMachine.get b (cleaned c).gate=[]) ∧
      (∀ b : FieldProductScanBankMachine.Bank, FieldProductScanBankMachine.get b (cleaned c)=[]) ∧
      FieldProductGateDrainMachine.persistent (cleaned c).gate=FieldProductGateDrainMachine.persistent c.gate := by
  have e : (cleaned c).gate=(gateCleaned c).gate := FieldProductScanBankMachine.erase_preserves_gate
    FieldProductScanBankMachine.inventory (gateCleaned c)
  refine ⟨?_,(FieldProductScanBankMachine.bank_drain (gateCleaned c)).2.1,?_⟩
  · rw [e]
    exact (FieldProductGateDrainMachine.gate_drain c.gate).2.1
  · rw [e]
    exact FieldProductGateDrainMachine.erase_preserves_persistent FieldProductGateDrainMachine.inventory c.gate

end Patience.Orders.Query.FieldProductScanDrainMachine
