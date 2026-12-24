module
public import Patience.OrdersRecipePowerMachine

/-! # Exact physical power for exchange's finite exponent in 0..12
The digit is finite control, not an unbounded binary or unary input.
Each exponent token is pushed by a separate state transition and
then consumed by the actual repeated-schoolbook source power. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeExchangeSmallPower

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit

inductive Config
  | seed (left : Fin 13) (base : Word) (exponent : Tape)
  | power (c : RecipePowerMachine.Config)
deriving DecidableEq, Repr

abbrev Control := Fin 13 ⊕ RecipePowerMachine.Control

def control : Config → Control
  | .seed i _ _ => .inl i
  | .power c => .inr (RecipePowerMachine.control c)

def step : Config → Config
  | .seed i a u =>
    if h : i.val=0 then .power (RecipePowerMachine.start u a)
    else .seed ⟨i.val-1,by omega⟩ a (()::u)
  | .power c => .power (RecipePowerMachine.step c)

def start (e : Fin 13) (a : Word) : Config := .seed e a []

def result : Config → Option Word
  | .power (.done _ a) => some a
  | _ => none

def run : ℕ → Config → Config
  | 0,c => c
  | k+1,c => run k (step c)

def Within (n : ℕ) (c z : Config) : Prop := ∃ k≤n, run k c=z

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

theorem real_tokens (n : ℕ) (h : n<13) (x : Word) (u : Tape) :
    run (n+1) (.seed ⟨n,h⟩ x u)=.power (RecipePowerMachine.start (List.replicate n ()++u) x) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [run]
    have e : step (.seed ⟨n+1,h⟩ x u)=.seed ⟨n,by omega⟩ x (()::u) := by
      simp only [step,Nat.succ_ne_zero,↓reduceDIte,Nat.add_sub_cancel]
    rw [e,ih (by omega)]
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]

theorem power_run (k : ℕ) (c : RecipePowerMachine.Config) :
    run k (.power c)=.power (RecipePowerMachine.run k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih _

def price (w : ℕ) (e : Fin 13) := e.val+1+RecipePowerMachine.price w e.val

theorem physical_power {w a : ℕ} (e : Fin 13) (ha : a<2^w) (h0 : 0<a) (hp : a^e.val<2^w) :
    Within (price w e) (start e (bits w a)) (.power (.done (bits w a) (bits w (a^e.val)))) := by
  have he := real_tokens e.val e.isLt (bits w a) []
  simp only [List.append_nil] at he
  have hh := RecipePowerMachine.physical_powW (n := e.val) ha h0 hp
  rw [powW_spec w a e.val h0 ha hp] at hh
  obtain ⟨k,hk,hk'⟩ := hh
  exact ⟨e.val+1+k,Nat.add_le_add_left hk _,by rw [run_add,start,he,power_run,hk']⟩

end Patience.Orders.Query.RecipeExchangeSmallPower
