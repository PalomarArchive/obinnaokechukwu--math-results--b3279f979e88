module
public import Patience.OrdersRecipeReserveNodeTM2
public import Patience.OrdersStackBankDrain
public import Patience.OrdersRecipeReserveDescentReset

/-! # Complete physical original reserve descent, including real restart
The serialized continuation survives. Pop exactly the two source seed
tokens and the six distinct expired width-bearing operand stacks. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeReserveDescentTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Bank := RecipeReserveNodeTM2.Bank
abbrev Alphabet := RecipeReserveNodeTM2.Alphabet
abbrev Stacks := RecipeReserveNodeTM2.Stacks
abbrev Register := RecipeReserveNodeTM2.Register

inductive Phase
  | node (q : RecipeReserveNodeTM2.Phase)
  | clear (a : Bool) (j : Fin 7)
  | done

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def layout : Layout Alphabet Alphabet := ⟨⟨id,injective_id⟩,fun _ => Equiv.refl _⟩

def bank (a : Bool) : Fin 7 → Bank
  | 0 => .inl (.inl (.inl .rounds))
  | 1 => .inl (.inl (.inr (.inl .out)))
  | 2 => .inl (.inl (RecipeReserveBaseTM2.powerKey a))
  | 3 => .inl (.inr (.inl .literal))
  | 4 => .inl (.inr (.inl .out))
  | 5 => .inl (.inr (.inr .literal))
  | 6 => .inl (.inr (.inr .out))

def levelKey : Bank := .inl (.inl (.inl .ell))
def templateKey : Bank := .inl (.inl (.inr (.inl .src)))

abbrev stackKey := RecipeReserveNodeTM2.stackKey

def next (a : Bool) (j : Fin 7) : Phase :=
  if h : j.val+1<7 then .clear a ⟨j.val+1,h⟩ else .done

def machine : Phase → Stmt
  | .node q => relocate layout Phase.node (fun r => .clear (r.getD false) 0)
      (RecipeReserveNodeTM2.machine q)
  | .clear a j => StackBankDrain.loop (bank a j) (.clear a j) (next a j)
  | .done => .halt

def initial (j : List Unit) (t : List Bool) (tail : List (Option Bool)) (v : Register) : Cfg :=
  ⟨some (.node (.prev (.pref (.seed false)))),v,(RecipeReserveNodeTM2.initial j t tail v).stk⟩

def clean (j : List Unit) (t : List Bool) (tail : List (Option Bool)) : Stacks
  | .inl (.inl (.inl .ell)) => j
  | .inl (.inl (.inr (.inl .src))) => t
  | .inr (.inr _) => tail
  | _ => []

def parked (j : ℕ) (t : List Bool) (w : ℕ) (tail : List (Option Bool)) (a : Bool) : Stacks :=
  let p := 3^(2*j+3)
  RecipeReserveNodeTM2.terminal (RecipeReserveBaseTM2.finished (List.replicate j ()) t
    (bits w 3) (bits w p) (bits w 1) (bits w (p+1)) (bits w 4) (bits w (baseFactor j)) a) tail

def retire (a : Bool) (s : Stacks) (j : Fin 7) : Stacks := update s (bank a j) []

theorem slots_injective (a : Bool) : Injective (bank a) := by
  cases a <;> decide

theorem stack_calls (q : Phase) : stackCalls (machine q)≤1 := by
  cases q with
  | node q => rw [machine,relocate_calls]; exact RecipeReserveNodeTM2.stack_calls q
  | clear a j => rw [machine,StackBankDrain.stack_calls]
  | done => exact Nat.zero_le _

theorem frame_project (s : Stacks) : project layout s=s := by
  funext j
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem retired_other (a : Bool) (s : Stacks) (i j : Fin 7) (h : i≠j) :
    retire a s j (bank a i)=s (bank a i) :=
  Function.update_of_ne (fun e => h (slots_injective _ e)) _ _

private theorem clear_stage (a : Bool) (s : Stacks) (j : Fin 7) (v : Register) :
    Ticks (TM2.step machine) ((s (bank a j)).length+1) ⟨some (.clear a j),v,s⟩
      ⟨some (next a j),none,retire a s j⟩ :=
  StackBankDrain.drain machine (bank a j) (.clear a j) (next a j) rfl s v

private theorem parked_length (a : Bool) (j w : ℕ) (t : List Bool) (tail : List (Option Bool))
    (i : Fin 7) : ((parked j t w tail a) (bank a i)).length=if i=0 then 2 else w := by
  fin_cases i <;> cases a <;>
    simp [parked,bank,RecipeReserveNodeTM2.terminal,RecipeReserveBaseTM2.finished,
      CapIncrementTM2.owned,CapScaleTM2.owned,RecipeReserveBasePrefixTM2.terminal,
      RecipeReserveBaseTM2.powerKey,RecipePowerTM2.stackWords,RecipePowerLoopTM2.owned,bits_length]

theorem final_frame (a : Bool) (j w : ℕ) (t : List Bool) (tail : List (Option Bool)) :
    let s := parked j t w tail a
    retire a (retire a (retire a (retire a (retire a (retire a (retire a s 0) 1) 2) 3) 4) 5) 6
      =clean (List.replicate j ()) t tail := by
  intro s
  funext k
  cases a <;> cases k with
  | inl k =>
    cases k with
    | inl k =>
      cases k with
      | inl k => cases k <;> rfl
      | inr k =>
        cases k with
        | inl k => cases k <;> rfl
        | inr k =>
          cases k with
          | inl k => cases k <;> rfl
          | inr k => cases k <;> rfl
    | inr k =>
      cases k with
      | inl k => cases k <;> rfl
      | inr k => cases k <;> rfl
  | inr k =>
    cases k with
    | inl k => cases k <;> rfl
    | inr k => cases k; rfl

theorem encoded_cleanup (a : Bool) (j w : ℕ) (t : List Bool) (tail : List (Option Bool)) (v : Register) :
    Ticks (TM2.step machine) (6*w+10) ⟨some (.clear a 0),v,parked j t w tail a⟩
      ⟨none,none,clean (List.replicate j ()) t tail⟩ := by
  let s₀ := parked j t w tail a
  let s₁ := retire a s₀ 0
  let s₂ := retire a s₁ 1
  let s₃ := retire a s₂ 2
  let s₄ := retire a s₃ 3
  let s₅ := retire a s₄ 4
  let s₆ := retire a s₅ 5
  let s₇ := retire a s₆ 6
  have h0 := clear_stage a s₀ 0 v
  have l0 : (s₀ (bank a 0)).length=2 := by simpa using parked_length a j w t tail 0
  rw [l0] at h0
  have h1 := clear_stage a s₁ 1 none
  have e1_0 : s₁ (bank a 1)=s₀ (bank a 1) := retired_other a s₀ 1 0 (by decide)
  rw [e1_0] at h1
  have l1 : (s₀ (bank a 1)).length=w := by simpa using parked_length a j w t tail 1
  rw [l1] at h1
  have h2 := clear_stage a s₂ 2 none
  have e2_1 : s₂ (bank a 2)=s₁ (bank a 2) := retired_other a s₁ 2 1 (by decide)
  rw [e2_1] at h2
  have e2_0 : s₁ (bank a 2)=s₀ (bank a 2) := retired_other a s₀ 2 0 (by decide)
  rw [e2_0] at h2
  have l2 : (s₀ (bank a 2)).length=w := by simpa using parked_length a j w t tail 2
  rw [l2] at h2
  have h3 := clear_stage a s₃ 3 none
  have e3_2 : s₃ (bank a 3)=s₂ (bank a 3) := retired_other a s₂ 3 2 (by decide)
  rw [e3_2] at h3
  have e3_1 : s₂ (bank a 3)=s₁ (bank a 3) := retired_other a s₁ 3 1 (by decide)
  rw [e3_1] at h3
  have e3_0 : s₁ (bank a 3)=s₀ (bank a 3) := retired_other a s₀ 3 0 (by decide)
  rw [e3_0] at h3
  have l3 : (s₀ (bank a 3)).length=w := by simpa using parked_length a j w t tail 3
  rw [l3] at h3
  have h4 := clear_stage a s₄ 4 none
  have e4_3 : s₄ (bank a 4)=s₃ (bank a 4) := retired_other a s₃ 4 3 (by decide)
  rw [e4_3] at h4
  have e4_2 : s₃ (bank a 4)=s₂ (bank a 4) := retired_other a s₂ 4 2 (by decide)
  rw [e4_2] at h4
  have e4_1 : s₂ (bank a 4)=s₁ (bank a 4) := retired_other a s₁ 4 1 (by decide)
  rw [e4_1] at h4
  have e4_0 : s₁ (bank a 4)=s₀ (bank a 4) := retired_other a s₀ 4 0 (by decide)
  rw [e4_0] at h4
  have l4 : (s₀ (bank a 4)).length=w := by simpa using parked_length a j w t tail 4
  rw [l4] at h4
  have h5 := clear_stage a s₅ 5 none
  have e5_4 : s₅ (bank a 5)=s₄ (bank a 5) := retired_other a s₄ 5 4 (by decide)
  rw [e5_4] at h5
  have e5_3 : s₄ (bank a 5)=s₃ (bank a 5) := retired_other a s₃ 5 3 (by decide)
  rw [e5_3] at h5
  have e5_2 : s₃ (bank a 5)=s₂ (bank a 5) := retired_other a s₂ 5 2 (by decide)
  rw [e5_2] at h5
  have e5_1 : s₂ (bank a 5)=s₁ (bank a 5) := retired_other a s₁ 5 1 (by decide)
  rw [e5_1] at h5
  have e5_0 : s₁ (bank a 5)=s₀ (bank a 5) := retired_other a s₀ 5 0 (by decide)
  rw [e5_0] at h5
  have l5 : (s₀ (bank a 5)).length=w := by simpa using parked_length a j w t tail 5
  rw [l5] at h5
  have h6 := clear_stage a s₆ 6 none
  have e6_5 : s₆ (bank a 6)=s₅ (bank a 6) := retired_other a s₅ 6 5 (by decide)
  rw [e6_5] at h6
  have e6_4 : s₅ (bank a 6)=s₄ (bank a 6) := retired_other a s₄ 6 4 (by decide)
  rw [e6_4] at h6
  have e6_3 : s₄ (bank a 6)=s₃ (bank a 6) := retired_other a s₃ 6 3 (by decide)
  rw [e6_3] at h6
  have e6_2 : s₃ (bank a 6)=s₂ (bank a 6) := retired_other a s₂ 6 2 (by decide)
  rw [e6_2] at h6
  have e6_1 : s₂ (bank a 6)=s₁ (bank a 6) := retired_other a s₁ 6 1 (by decide)
  rw [e6_1] at h6
  have e6_0 : s₁ (bank a 6)=s₀ (bank a 6) := retired_other a s₀ 6 0 (by decide)
  rw [e6_0] at h6
  have l6 : (s₀ (bank a 6)).length=w := by simpa using parked_length a j w t tail 6
  rw [l6] at h6
  have k1 := ticks_join h0 h1
  have k2 := ticks_join k1 h2
  have k3 := ticks_join k2 h3
  have k4 := ticks_join k3 h4
  have k5 := ticks_join k4 h5
  have k6 := ticks_join k5 h6

  have hf : s₇=clean (List.replicate j ()) t tail := final_frame a j w t tail
  have e : (2+1)+(w+1)+(w+1)+(w+1)+(w+1)+(w+1)+(w+1)+1=6*w+10 := by omega
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,none,s₇⟩ ⟨none,none,s₇⟩ := ticks_one rfl
  have k₇ := ticks_join k6 stop
  rw [e,hf] at k₇
  exact k₇

def price (j w : ℕ) := RecipeReserveNodeTM2.price j w+6*w+10

end Patience.Orders.Query.RecipeReserveDescentTM2
