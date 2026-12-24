module
public import Patience.OrdersTensorStreamRefinement

/-! # One live tensor iteration on the sequential source
The record reader's two output banks are exactly the degree and
divisor banks of the head machine (aliases, not copies). The returned
configuration preserves also the live head auxiliary banks; this
controller never discards them to fake a loop restart.
-/
@[expose] public section
namespace Patience.Orders.Query.TensorStreamHeadMachine

open Patience.Orders.Binary

inductive Config where
  | load (sign : Bool) (xs ys : List Bool) (reader : TensorStreamMachine.Config)
  | head (sign : Bool) (source : List TensorStreamMachine.Symbol) (body : RadixFactorHeadMachine.Config)
  | ready (sign : Bool) (source : List TensorStreamMachine.Symbol) (body : RadixFactorHeadMachine.Config)
  | exhausted (sign : Bool) (xs ys : List Bool) (reader : TensorStreamMachine.Config)
deriving DecidableEq, Repr

abbrev Control := (Bool × TensorStreamMachine.Phase) ⊕
  ((Bool × RadixFactorHeadMachine.Control) ⊕
    ((Bool × RadixFactorHeadMachine.Control) ⊕ (Bool × TensorStreamMachine.Phase)))

def control : Config → Control
  | .load s _ _ c => .inl (s,c.phase)
  | .head s _ c => .inr (.inl (s,RadixFactorHeadMachine.control c))
  | .ready s _ c => .inr (.inr (.inl (s,RadixFactorHeadMachine.control c)))
  | .exhausted s _ _ c => .inr (.inr (.inr (s,c.phase)))

def activate (t : FactorDispatchMachine.Tag) (degree : List Unit) (divisor xs ys : List Bool) :
    RadixFactorHeadMachine.Config :=
  ⟨.reverseRaw true,xs,ys,divisor,DivisionMachine.start [] [],
    DivisionMachine.start [] [],[],.pending t degree [] []⟩

def step : Config → Config
  | .load s xs ys c =>
    match c.phase with
    | .ready t => .head s c.source (activate t c.degree c.divisor xs ys)
    | .exhausted => .exhausted s xs ys c
    | _ => .load s xs ys (TensorStreamMachine.step c)
  | .head s src c =>
    if c.phase=.done then
      match FactorDispatchMachine.output c.factor with
      | b::_ => .ready (s == b) src c
      | [] => .head s src c
    else .head s src (RadixFactorHeadMachine.step c)
  | c => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def price (w : ℕ) (f : Factor) : ℕ :=
  TensorStreamMachine.transferPrice w f+RadixFactorHeadMachine.headPrice w f+2

end Patience.Orders.Query.TensorStreamHeadMachine
