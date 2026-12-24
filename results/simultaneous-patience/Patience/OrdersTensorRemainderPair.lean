module
public import Patience.OrdersTensorRemainder

/-! # Route the two actual remainder banks and empty the old divisor
The two trim calls alias the existing divider remainder banks and
one initially empty temporary stack. The old divisor is discarded one
bit at a time. The accumulator, sequential stream, factor scratch
and all other head banks are retained verbatim.
-/
@[expose] public section
namespace Patience.Orders.Query.TensorRemainderPairMachine

open Patience.Orders.Binary

inductive Phase where
  | trim (left : Bool) (localPC : TensorRemainderMachine.Phase)
  | divisor | done
deriving DecidableEq, Repr

instance : Finite Phase := Finite.of_injective
  (fun p => match p with
    | .trim l q => Sum.inl (l,q)
    | .divisor => Sum.inr false
    | .done => Sum.inr true)
  (by intro a b h; cases a <;> cases b <;> simp_all)

structure Config where
  phase : Phase
  acc : Bool
  source : List TensorStreamMachine.Symbol
  body : RadixFactorHeadMachine.Config
  temp : List Bool
deriving DecidableEq, Repr

abbrev Control := Phase × Bool × RadixFactorHeadMachine.Control

def control (c : Config) : Control := ⟨c.phase,c.acc,RadixFactorHeadMachine.control c.body⟩

def bank (l : Bool) (c : RadixFactorHeadMachine.Config) : List Bool :=
  (RadixFactorHeadMachine.divBank l c).remainder

def write (l : Bool) (c : RadixFactorHeadMachine.Config) (bs : List Bool) :
    RadixFactorHeadMachine.Config :=
  RadixFactorHeadMachine.setDivBank l c {RadixFactorHeadMachine.divBank l c with remainder := bs}

theorem write_self (l : Bool) (c : RadixFactorHeadMachine.Config) :
    write l c (bank l c)=c := by
  cases c with
  | mk p x y d u v t z => cases u; cases v; cases l <;> rfl

theorem write_same (l : Bool) (c : RadixFactorHeadMachine.Config) (xs ys : List Bool) :
    write l (write l c xs) ys=write l c ys := by cases l <;> rfl

theorem bank_write (l : Bool) (c : RadixFactorHeadMachine.Config) (xs : List Bool) :
    bank l (write l c xs)=xs := by cases l <;> rfl

def place (l : Bool) (c : Config) (z : TensorRemainderMachine.Config) : Config :=
  {c with phase := .trim l z.phase, body := write l c.body z.original,temp := z.temp}

def step (c : Config) : Config :=
  match c.phase with
  | .trim l .done => {c with phase := if l then .trim false .read else .divisor}
  | .trim l p => place l c (TensorRemainderMachine.step ⟨p,bank l c.body,c.temp⟩)
  | .divisor =>
    match c.body.divisor with
    | [] => {c with phase := .done}
    | _::xs => {c with body := {c.body with divisor := xs}}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (s : Bool) (src : List TensorStreamMachine.Symbol) (body : RadixFactorHeadMachine.Config) :
    Config := ⟨.trim true .read,s,src,body,[]⟩

def price (w : ℕ) : ℕ := 2*TensorRemainderMachine.price w+(w+1)+3

end Patience.Orders.Query.TensorRemainderPairMachine
