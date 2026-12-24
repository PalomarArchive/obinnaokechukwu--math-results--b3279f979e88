module
public import Patience.OrdersFieldSquareBudget
public import Patience.OrdersFieldModulusBudget

/-! # Physical cleanup of the existing FullField-owned data banks
Compose the square, modulus and comparison drains over their actual
nested control frames. External operand views are never cleared by
this controller.
-/
@[expose] public section
namespace Patience.Orders.Query.FullFieldOwnedDrainMachine

open Patience.Orders.FieldSearch

inductive Phase where
  | square (sub : FieldSquareDrainMachine.Phase)
  | modulus (sub : FieldModulusDrainMachine.Phase)
  | compare (bank : Option FullFieldComparisonDrainMachine.Bank)
  | done
deriving DecidableEq, Repr

private def phaseCode : Phase → Option (Sum FieldSquareDrainMachine.Phase
    (Sum FieldModulusDrainMachine.Phase (Option FullFieldComparisonDrainMachine.Bank)))
  | .square p => some (.inl p)
  | .modulus p => some (.inr (.inl p))
  | .compare p => some (.inr (.inr p))
  | .done => none

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode])

structure Config where
  phase : Phase
  body : FullFieldMachine.Config
deriving DecidableEq, Repr

abbrev Control := Phase × FullFieldMachine.Control

def control (c : Config) : Control := ⟨c.phase,FullFieldMachine.control c.body⟩

def placeSquare (c : FullFieldMachine.Config) (q : FieldSquareDrainMachine.Config) : Config :=
  ⟨.square q.phase,{c with sq := q.body}⟩

def placeModulus (c : FullFieldMachine.Config) (q : FieldModulusDrainMachine.Config) : Config :=
  ⟨.modulus q.phase,{c with mdl := q.body}⟩

def placeCompare (q : FullFieldComparisonDrainMachine.Config) : Config := ⟨.compare q.current,q.body⟩

def step (c : Config) : Config :=
  match c.phase with
  | .square .done => placeModulus c.body (FieldModulusDrainMachine.start c.body.mdl)
  | .square q => placeSquare c.body (FieldSquareDrainMachine.step ⟨q,c.body.sq⟩)
  | .modulus .done => placeCompare (FullFieldComparisonDrainMachine.start c.body)
  | .modulus q => placeModulus c.body (FieldModulusDrainMachine.step ⟨q,c.body.mdl⟩)
  | .compare none => {c with phase := .done}
  | .compare (some b) => placeCompare (FullFieldComparisonDrainMachine.step ⟨some b,c.body⟩)
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (c : FullFieldMachine.Config) : Config := placeSquare c (FieldSquareDrainMachine.start c.sq)

def squareCleaned (c : FullFieldMachine.Config) : FullFieldMachine.Config :=
  {c with sq := FieldSquareDrainMachine.cleaned c.sq}

def modulusCleaned (c : FullFieldMachine.Config) : FullFieldMachine.Config :=
  {squareCleaned c with mdl := FieldModulusDrainMachine.cleaned c.mdl}

def cleaned (c : FullFieldMachine.Config) : FullFieldMachine.Config :=
  FullFieldComparisonDrainMachine.eraseFor FullFieldComparisonDrainMachine.inventory (modulusCleaned c)

def occupancy (c : FullFieldMachine.Config) : ℕ :=
  FieldSquareDrainMachine.occupancy c.sq+FieldModulusDrainMachine.occupancy c.mdl+
    FullFieldComparisonDrainMachine.occupancy c

theorem square_done (n : ℕ) (z : FieldSquareDrainMachine.Config) (h : z.phase=.done) :
    FieldSquareDrainMachine.run n z=z := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [FieldSquareDrainMachine.run,FieldSquareDrainMachine.step,h] using ih

theorem lift_square (n : ℕ) (host : FullFieldMachine.Config)
    (z q : FieldSquareDrainMachine.Config) (h : FieldSquareDrainMachine.run n z=q) :
    ∃ k≤n, run k (placeSquare host z)=placeSquare host q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg (placeSquare host) h⟩
  | succ n ih =>
    by_cases hp : z.phase=.done
    · exact ⟨0,Nat.zero_le _,congrArg (placeSquare host) ((square_done (n+1) z hp).symm.trans h)⟩
    · obtain ⟨k,hk,e⟩ := ih (FieldSquareDrainMachine.step z) h
      have he : step (placeSquare host z)=placeSquare host (FieldSquareDrainMachine.step z) := by
        rcases z with ⟨p,b⟩
        cases p <;> first | rfl | exact False.elim (hp rfl)
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

theorem modulus_done (n : ℕ) (z : FieldModulusDrainMachine.Config) (h : z.phase=.done) :
    FieldModulusDrainMachine.run n z=z := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [FieldModulusDrainMachine.run,FieldModulusDrainMachine.step,h] using ih

theorem lift_modulus (n : ℕ) (host : FullFieldMachine.Config)
    (z q : FieldModulusDrainMachine.Config) (h : FieldModulusDrainMachine.run n z=q) :
    ∃ k≤n, run k (placeModulus host z)=placeModulus host q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg (placeModulus host) h⟩
  | succ n ih =>
    by_cases hp : z.phase=.done
    · exact ⟨0,Nat.zero_le _,congrArg (placeModulus host) ((modulus_done (n+1) z hp).symm.trans h)⟩
    · obtain ⟨k,hk,e⟩ := ih (FieldModulusDrainMachine.step z) h
      have he : step (placeModulus host z)=placeModulus host (FieldModulusDrainMachine.step z) := by
        rcases z with ⟨p,b⟩
        cases p <;> first | rfl | exact False.elim (hp rfl)
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

theorem lift_compare (n : ℕ) (z q : FullFieldComparisonDrainMachine.Config)
    (h : FullFieldComparisonDrainMachine.run n z=q) :
    ∃ k≤n, run k (placeCompare z)=placeCompare q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg placeCompare h⟩
  | succ n ih =>
    cases hz : z.current with
    | none =>
      have ht : ∀ j, FullFieldComparisonDrainMachine.run j z=z := by
        intro j
        induction j with
        | zero => rfl
        | succ j hj => simpa only [FullFieldComparisonDrainMachine.run,FullFieldComparisonDrainMachine.step,hz] using hj
      exact ⟨0,Nat.zero_le _,congrArg placeCompare ((ht (n+1)).symm.trans h)⟩
    | some b =>
      obtain ⟨k,hk,e⟩ := ih (FullFieldComparisonDrainMachine.step z) h
      have he : step (placeCompare z)=placeCompare (FullFieldComparisonDrainMachine.step z) := by
        cases z
        cases hz
        rfl
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

def comparisonStart (c : FullFieldMachine.Config) : Config :=
  placeCompare (FullFieldComparisonDrainMachine.start (modulusCleaned c))

def modulusStart (c : FullFieldMachine.Config) : Config :=
  placeModulus (squareCleaned c) (FieldModulusDrainMachine.start c.mdl)

theorem square_stage (c : FullFieldMachine.Config) :
    ∃ n≤FieldProductGateDrainMachine.occupancy c.sq.inner.scan.gate.square+18, run n (start c)=placeSquare c (FieldSquareDrainMachine.afterSquare c.sq) := by
  obtain ⟨n,hn,h⟩ := FieldSquareDrainMachine.square_stage c.sq
  obtain ⟨k,hk,e⟩ := lift_square n c _ _ h
  exact ⟨k,hk.trans hn,e⟩

theorem multiple_stage (c : FullFieldMachine.Config) :
    ∃ n≤FieldProductGateDrainMachine.occupancy c.sq.inner.scan.gate.multiple+18, run n (placeSquare c (FieldSquareDrainMachine.afterSquare c.sq))=placeSquare c (FieldSquareDrainMachine.afterChildren c.sq) := by
  obtain ⟨n,hn,h⟩ := FieldSquareDrainMachine.multiple_stage c.sq
  obtain ⟨k,hk,e⟩ := lift_square n c _ _ h
  exact ⟨k,hk.trans hn,e⟩

theorem gate_local_stage (c : FullFieldMachine.Config) :
    ∃ n≤FieldRootGateBankMachine.localOccupancy c.sq.inner.scan.gate+8, run n (placeSquare c (FieldSquareDrainMachine.afterChildren c.sq))=placeSquare c (FieldSquareDrainMachine.afterGate c.sq) := by
  obtain ⟨n,hn,h⟩ := FieldSquareDrainMachine.gate_local_stage c.sq
  obtain ⟨k,hk,e⟩ := lift_square n c _ _ h
  exact ⟨k,hk.trans hn,e⟩

theorem scan_local_stage (c : FullFieldMachine.Config) :
    ∃ n≤FieldRootScanBankMachine.localOccupancy c.sq.inner.scan+9, run n (placeSquare c (FieldSquareDrainMachine.afterGate c.sq))=placeSquare c (FieldSquareDrainMachine.afterScan c.sq) := by
  obtain ⟨n,hn,h⟩ := FieldSquareDrainMachine.scan_local_stage c.sq
  obtain ⟨k,hk,e⟩ := lift_square n c _ _ h
  exact ⟨k,hk.trans hn,e⟩

theorem square_local_stage (c : FullFieldMachine.Config) :
    ∃ n≤FieldSquareBankMachine.localOccupancy c.sq+7,
      run n (placeSquare c (FieldSquareDrainMachine.afterScan c.sq))=
        placeSquare c ⟨.done,FieldSquareDrainMachine.cleaned c.sq⟩ := by
  obtain ⟨n,hn,h⟩ := FieldSquareDrainMachine.local_stage c.sq
  obtain ⟨k,hk,e⟩ := lift_square n c _ _ h
  rw [FieldSquareDrainMachine.local_occupancy_scanCleaned] at hn
  exact ⟨k,hk.trans hn,e⟩

theorem square_to_modulus (c : FullFieldMachine.Config) :
    run 1 (placeSquare c ⟨.done,FieldSquareDrainMachine.cleaned c.sq⟩)=modulusStart c := by
  simp only [run,step,placeSquare,placeModulus,modulusStart,squareCleaned]

theorem modulus_child_stage (c : FullFieldMachine.Config) :
    ∃ n≤FieldProductGateDrainMachine.occupancy (FieldModulusDrainMachine.sourceScan c.mdl).gate+18,
      run n (modulusStart c)=placeModulus (squareCleaned c) (FieldModulusDrainMachine.afterChild c.mdl) := by
  obtain ⟨n,hn,h⟩ := FieldModulusDrainMachine.child_stage c.mdl
  obtain ⟨k,hk,e⟩ := lift_modulus n (squareCleaned c) _ _ h
  exact ⟨k,hk.trans hn,e⟩

theorem modulus_scan_stage (c : FullFieldMachine.Config) :
    ∃ n≤FieldProductScanBankMachine.localOccupancy (FieldModulusDrainMachine.sourceScan c.mdl)+9,
      run n (placeModulus (squareCleaned c) (FieldModulusDrainMachine.afterChild c.mdl))=
        placeModulus (squareCleaned c) (FieldModulusDrainMachine.afterScan c.mdl) := by
  obtain ⟨n,hn,h⟩ := FieldModulusDrainMachine.scan_stage c.mdl
  obtain ⟨k,hk,e⟩ := lift_modulus n (squareCleaned c) _ _ h
  exact ⟨k,hk.trans hn,e⟩

set_option maxHeartbeats 650000 in
theorem modulus_local_stage (c : FullFieldMachine.Config) :
    ∃ n≤FieldModulusBankMachine.localOccupancy c.mdl+20,
      run n (placeModulus (squareCleaned c) (FieldModulusDrainMachine.afterScan c.mdl))=
        comparisonStart c := by
  obtain ⟨n,hn,h⟩ := FieldModulusDrainMachine.local_stage c.mdl
  rw [FieldModulusDrainMachine.local_occupancy_scanCleaned] at hn
  obtain ⟨k,hk,e⟩ := lift_modulus n (squareCleaned c) _ _ h
  have ht : run 1 (placeModulus (squareCleaned c) ⟨.done,FieldModulusDrainMachine.cleaned c.mdl⟩)=
      comparisonStart c := rfl
  refine ⟨k+1,by omega,?_⟩
  rw [run_add k 1,e,ht]

theorem comparison_occupancy_frame (c : FullFieldMachine.Config) :
    FullFieldComparisonDrainMachine.occupancy (modulusCleaned c)=FullFieldComparisonDrainMachine.occupancy c := by
  simp only [FullFieldComparisonDrainMachine.occupancy,modulusCleaned,squareCleaned]

set_option maxHeartbeats 650000 in
theorem comparison_stage (c : FullFieldMachine.Config) :
    ∃ n≤FullFieldComparisonDrainMachine.occupancy c+9,
      run n (comparisonStart c)=⟨.done,cleaned c⟩ := by
  let d := modulusCleaned c
  have hh : FullFieldComparisonDrainMachine.run (FullFieldComparisonDrainMachine.costFor
      FullFieldComparisonDrainMachine.inventory d) (FullFieldComparisonDrainMachine.start d)=
      ⟨none,cleaned c⟩ := (FullFieldComparisonDrainMachine.comparison_drain d).1
  obtain ⟨k,hk,e⟩ := lift_compare _ _ _ hh
  have ht : run 1 (placeCompare ⟨none,cleaned c⟩)=⟨.done,cleaned c⟩ := rfl
  rw [FullFieldComparisonDrainMachine.inventory_cost] at hk
  change k≤FullFieldComparisonDrainMachine.occupancy (modulusCleaned c)+8 at hk
  rw [comparison_occupancy_frame] at hk
  refine ⟨k+1,by omega,?_⟩
  change run (k+1) (placeCompare (FullFieldComparisonDrainMachine.start d))=_
  rw [run_add k 1,e,ht]

end Patience.Orders.Query.FullFieldOwnedDrainMachine
