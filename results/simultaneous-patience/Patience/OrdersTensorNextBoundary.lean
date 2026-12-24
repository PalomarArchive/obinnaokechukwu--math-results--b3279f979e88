module
public import Patience.OrdersTensorNumericRearm
public import Patience.OrdersFactorRetire

/-! # Physical handoff from a retired head to the prepared next head

Raw addresses and input stream keep their original bank names.  The old
scratch frame has disjoint numeric and factor owners; it contains
neither a saved copy of the input words nor the stream.  The handoff
is a finite control switch from a separately certified empty retired
frame to the existing sequential factor reader.
-/
@[expose] public section
namespace Patience.Orders.Query.TensorNextBoundaryMachine

open Patience.Orders.Binary

structure RetiredBanks where
  pc : RadixFactorHeadMachine.Phase
  divisor : List Bool
  dl : DivisionMachine.Config
  dr : DivisionMachine.Config
  work : List Bool
  factor : FactorRetireMachine.Config
deriving DecidableEq, Repr

def packRetired (c : RadixFactorHeadMachine.Config) (f : FactorRetireMachine.Config) : RetiredBanks :=
  ⟨c.phase,c.divisor,c.divL,c.divR,c.work,f⟩

def reusable (c : RetiredBanks) : Prop :=
  c.pc=.reverseRaw true ∧ c.divisor=[] ∧ c.dl=DivisionMachine.start [] [] ∧
    c.dr=DivisionMachine.start [] [] ∧ c.work=[] ∧ FactorRetireMachine.empty c.factor

def factorDone : FactorRetireMachine.Config → Bool
  | .fixed c => decide (c.phase=.done)
  | .paley c => decide (c.phase=.done)
  | .pending .. => false

theorem reusable_done (c : RetiredBanks) (h : reusable c) : factorDone c.factor=true := by
  have p := h.2.2.2.2.2
  cases he : c.factor with
  | pending t d l r => simp only [he,FactorRetireMachine.empty] at p
  | fixed z => simp only [he,FactorRetireMachine.empty] at p; simp [factorDone,p.1]
  | paley z => simp only [he,FactorRetireMachine.empty] at p; simp [factorDone,p.1]

inductive Config where
  | boundary (acc : Bool) (src : List TensorStreamMachine.Symbol) (rawL rawR : List Bool)
      (retired : RetiredBanks)
  | active (state : TensorStreamHeadMachine.Config)
deriving DecidableEq, Repr

abbrev Control := (Bool × RadixFactorHeadMachine.Phase × DivisionMachine.Phase × ConditionalMachine.Control ×
    DivisionMachine.Phase × ConditionalMachine.Control × FactorRetireMachine.Control) ⊕
  TensorStreamHeadMachine.Control

def control : Config → Control
  | .boundary s _ _ _ z => .inl ⟨s,z.pc,z.dl.pc,z.dl.sub.pc,z.dr.pc,z.dr.sub.pc,FactorRetireMachine.control z.factor⟩
  | .active c => .inr (TensorStreamHeadMachine.control c)

def step : Config → Config
  | here@(.boundary s src x y r) =>
    if factorDone r.factor then
      .active (.load s x y (TensorStreamMachine.start src))
    else here
  | .active c => .active (TensorStreamHeadMachine.step c)

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

theorem run_active (n : ℕ) (c : TensorStreamHeadMachine.Config) :
    run n (.active c)=.active (TensorStreamHeadMachine.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

theorem handoff (s : Bool) (src : List TensorStreamMachine.Symbol) (x y : List Bool)
    (r : RetiredBanks) (h : reusable r) :
    run 1 (.boundary s src x y r)=.active (.load s x y (TensorStreamMachine.start src)) := by
  simp only [run,step,reusable_done r h,ite_true]

/-- The real numeric phases and the actual branch retirement yield a
reusable boundary. This statement recognizes the retired endpoint;
it does not replace any of the individually verified drain steps. -/
theorem previous_head_reusable (c : RadixFactorHeadMachine.Config) (a b l r : List Bool) (answer : Bool)
    (h : RadixFactorHeadMachine.numericFrame c a b) (ha : FactorDispatchMachine.output c.factor=[answer]) :
    let z := TensorNumericRearmMachine.metadata (TensorNumericRearmMachine.routed c l r)
    reusable (packRetired z (FactorRetireMachine.finished c.factor)) := by
  rcases TensorNumericRearmMachine.restart_numeric c a b l r h with ⟨hL,hR,hP,_,_,hD,hW,_⟩
  exact ⟨hP,hD,hL,hR,hW,FactorRetireMachine.finished_empty c.factor answer ha⟩

/-- A certified empty retired frame executes one finite handoff, reads
the original next prepared record from the same source stream, and
executes the actual next mixed-radix head and Boolean accumulator. -/
theorem next_prepared_head {w : ℕ} (hw : 3<2^w) (s : Bool) (r : RetiredBanks) (hr : reusable r)
    (f : Factor) (fs : List Factor) (hF : width (f::fs)<2^w) (i j : Fin (width (f::fs))) :
    ∃ n≤1+TensorStreamHeadMachine.price w f, ∃ z : RadixFactorHeadMachine.Config,
      let d := width fs
      let b := (factorAt f (i.val/d) (j.val/d)).1
      run n (.boundary s (TensorStreamMachine.prepared w (f::fs)) (bits w i.val) (bits w j.val) r)=
        .active (.ready (s==b) (TensorStreamMachine.prepared w fs) z) ∧
      RadixFactorHeadMachine.answered z b (bits (w+1) (i.val%d)) (bits (w+1) (j.val%d)) (bits (w+1) d) := by
  obtain ⟨n,hn,z,h,hz⟩ := TensorStreamHeadMachine.prepared_head_input hw s f fs hF i j
  refine ⟨1+n,Nat.add_le_add_left hn 1,z,?_,hz⟩
  rw [run_add 1 n,handoff _ _ _ _ r hr,run_active,h]

theorem next_empty (w : ℕ) (s : Bool) (x y : List Bool) (r : RetiredBanks) (hr : reusable r) :
    run 3 (.boundary s (TensorStreamMachine.prepared w []) x y r)=
      .active (.exhausted s x y ⟨.exhausted,[],[],[]⟩) := by
  change run (1+2) _=_
  rw [run_add 1 2,handoff _ _ _ _ r hr,run_active,TensorStreamHeadMachine.empty_input w]

end Patience.Orders.Query.TensorNextBoundaryMachine
