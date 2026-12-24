module
public import Patience.OrdersFieldProgram

/-! # Boolean gates for ternary convolution
Trits use two rails indicating "one" and "two". Every arithmetic primitive
below is implemented by a fixed AND/OR/NOT circuit. Counts include repeated
subexpressions: gate sharing is not required for these bounds. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.Gates
open Patience.Orders.FieldSearch

inductive Expr | input (i : Fin 4) | inv (a : Expr) | conj (a b : Expr) | disj (a b : Expr)
deriving Repr,DecidableEq

def eval (v : Fin 4 → Bool) : Expr → Bool
  | .input i => v i
  | .inv a => !(eval v a)
  | .conj a b => eval v a && eval v b
  | .disj a b => eval v a || eval v b

def count : Expr → ℕ
  | .input _ => 0
  | .inv a => count a+1
  | .conj a b | .disj a b => count a+count b+1

abbrev Code := Bool × Bool
def encode (x : K) : Code := (decide (x=1),decide (x=2))
def decode (v : Code) : K := if v.1 then 1 else if v.2 then 2 else 0
theorem decode_encode : ∀ x : K,decode (encode x)=x := by decide

def wire (x y : K) : Fin 4 → Bool := ![(encode x).1,(encode x).2,(encode y).1,(encode y).2]

abbrev Circuit := Expr × Expr
def run (C : Circuit) (x y : K) : Code := (eval (wire x y) C.1,eval (wire x y) C.2)
def price (C : Circuit) := count C.1+count C.2

open Expr in
def add : Circuit :=
  let a := input 0; let b := input 1; let c := input 2; let d := input 3
  let x0 := inv (disj a b); let y0 := inv (disj c d)
  (disj (disj (conj x0 c) (conj a y0)) (conj b d),
   disj (disj (conj x0 d) (conj a c)) (conj b y0))

open Expr in
def mul : Circuit :=
  let a := input 0; let b := input 1; let c := input 2; let d := input 3
  (disj (conj a c) (conj b d),disj (conj a d) (conj b c))

open Expr in
def eq : Expr :=
  let a := input 0; let b := input 1; let c := input 2; let d := input 3
  let equal := fun u v => disj (conj u v) (conj (inv u) (inv v))
  conj (equal a c) (equal b d)

theorem add_correct : ∀ x y : K, run add x y=encode (x+y) := by decide
theorem mul_correct : ∀ x y : K, run mul x y=encode (x*y) := by decide
theorem eq_correct : ∀ x y : K, eval (wire x y) eq=decide (x=y) := by decide

theorem add_price : price add=18 := by decide
theorem mul_price : price mul=6 := by decide
theorem eq_price : count eq=11 := by decide

/-- A polynomial convolution coefficient is evaluated serially with one
multiply and one accumulator add circuit per term, starting from zero. -/
def coeffRun (u v : ℕ → K) (t : ℕ) : ℕ → K × ℕ
  | 0 => (0,0)
  | n+1 =>
    let z := coeffRun u v t n
    (decode (run add z.1 (decode (run mul (u n) (v (t-n))))),z.2+price mul+price add)

theorem coeff_run_spec (u v : ℕ → K) (t n : ℕ) :
    coeffRun u v t n=(∑ i ∈ Finset.range n,u i*v (t-i),n*24) := by
  induction n with
  | zero => simp [coeffRun]
  | succ n ih => simp [coeffRun,ih,Finset.sum_range_succ,mul_price,add_price,add_correct,mul_correct,decode_encode,Nat.succ_mul]

theorem coeff_run_full (u v : ℕ → K) (t : ℕ) :
    coeffRun u v t (t+1)=(productCoeff u v t,(t+1)*24) := coeff_run_spec u v t (t+1)

end Patience.Orders.FieldSearch.Gates
