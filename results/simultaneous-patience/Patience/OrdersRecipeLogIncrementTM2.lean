module
public import Patience.OrdersRecipeUnaryValueTM2
public import Patience.OrdersRecipeLogMachine

/-! # Exact standard source count increment and actual residue retirement
Routes the same original increment and retirement statements as the
checked unary loop, without consuming any extra width or loop token.
Stops at the real continuation label and reports output owner side. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeLogIncrementTM2
open Turing Patience.Orders.Binary StackLinker
open RecipeUnaryValueTM2 (Bank Alphabet Register Phase Stmt Cfg owned layout openCfg)
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls)

def machine : Phase → Stmt
  | .ready a => .load (fun _ => some a) .halt
  | p => RecipeUnaryValueTM2.machine p

def initial (a : Bool) (w : List Bool) : Cfg :=
  openCfg (.inc a (.lit (.take (.literal 1)))) none (owned a [] w [] [])

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | inc a p =>
    change stackCalls (RecipeUnaryValueTM2.machine (.inc a p))≤1
    exact RecipeUnaryValueTM2.stack_calls _
  | _ => first | exact le_rfl | exact Nat.zero_le _

theorem drain_old (a : Bool) (old lit out : List Bool) (r : Register) :
    Ticks (TM2.step machine) (old.length+1)
      (openCfg (.clearOld a) r (owned a [] old lit out))
      (openCfg (.clearOne a) none (owned a [] [] lit out)) := by
  induction old generalizing r with
  | nil => exact ticks_one (RecipeUnaryValueTM2.drain_old_empty a [] lit out r)
  | cons x xs ih =>
    exact .cons (RecipeUnaryValueTM2.drain_old_step a [] x xs lit out r) (ih (some x))

theorem drain_literal (a : Bool) (lit out : List Bool) (r : Register) :
    Ticks (TM2.step machine) (lit.length+1)
      (openCfg (.clearOne a) r (owned a [] [] lit out))
      (RecipeUnaryValueTM2.ready (!a) [] out) := by
  induction lit generalizing r with
  | nil => exact ticks_one (RecipeUnaryValueTM2.drain_lit_empty a [] out r)
  | cons x xs ih => exact .cons (RecipeUnaryValueTM2.drain_lit_step a [] x xs out r) (ih (some x))

theorem encoded_count {w x : ℕ} (h : x+1<2^w) (a : Bool) :
    ∃ n≤28*w+17, Ticks (TM2.step machine) n (initial a (bits w x))
      ⟨none,some (!a),owned (!a) [] (bits w (x+1)) [] []⟩ := by
  let old := bits w x
  let lit := bits w 1
  let out := bits w (x+1)
  obtain ⟨n,hn,r,hN⟩ := CapIncrementTM2.encoded_increment h
  have hR : Related (layout a) (Phase.inc a) (fun _ => .clearOld a)
      (CapIncrementTM2.input old) (initial a old) := by
    refine ⟨rfl,rfl,?_⟩
    rw [CapIncrementTM2.input_ownership]
    exact RecipeUnaryValueTM2.projection a [] old [] []
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next (layout a) (Phase.inc a) (fun _ => .clearOld a)
    CapIncrementTM2.machine machine (fun _ => rfl) hN hR
  have hs : s=owned a [] old lit out := RecipeUnaryValueTM2.framed a [] old lit out s hP
    (hF .todo (fun k => by cases k <;> cases a <;> decide))
  rw [hs] at hS
  have h0 := ticks_join hS (drain_old a old lit out r)
  have h1 := ticks_join h0 (drain_literal a lit out none)
  have h2 : Ticks (TM2.step machine) 1 (RecipeUnaryValueTM2.ready (!a) [] out)
      ⟨none,some (!a),owned (!a) [] out [] []⟩ := ticks_one rfl
  refine ⟨n+(old.length+1)+(lit.length+1)+1,by simp only [old,lit,bits_length];omega,?_⟩
  exact ticks_join h1 h2

end Patience.Orders.Query.RecipeLogIncrementTM2
