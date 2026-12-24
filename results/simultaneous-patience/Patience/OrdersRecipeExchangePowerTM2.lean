module
public import Patience.OrdersRecipeExchangeSmallPower
public import Patience.OrdersRecipePowerTM2

/-! # Finite exponent seed and source exchange power on physical stacks

The exponent digit is already in finite control. Each exponent token
is really pushed, then consumed by the original standard power child.
The operand and result owners are both exposed at halt. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeExchangePowerTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Bank := RecipePowerTM2.Bank
abbrev Alphabet := RecipePowerTM2.Alphabet
abbrev Register := RecipePowerTM2.Register
abbrev Stacks := RecipePowerTM2.Stacks

inductive Phase
  | seed (n : Fin 13)
  | power (q : RecipePowerTM2.Phase)
  | done

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev expKey : Bank := .inl .exp

def layout : Layout Alphabet Alphabet :=
  ⟨⟨id,injective_id⟩,fun _ => Equiv.refl _⟩

def machine : Phase → Stmt
  | .seed n =>
    if h : n.val=0 then .goto (fun _ => .power (.lit (.take (.literal 1))))
    else .push expKey (fun _ => ()) (.goto (fun _ => .seed ⟨n.val-1,by omega⟩))
  | .power p => relocate layout Phase.power (fun _ => .done) (RecipePowerTM2.machine p)
  | .done => .halt

def initial (e : Fin 13) (a : List Bool) (v : Register) : Cfg :=
  ⟨some (.seed e),v,RecipePowerTM2.stackWords false [] a []⟩

def price (w : ℕ) (e : Fin 13) := RecipeExchangeSmallPower.price w e+3

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | seed n =>
    simp only [machine]
    split
    · exact Nat.zero_le _
    · exact le_rfl
  | power q => rw [machine,relocate_calls]; exact RecipePowerTM2.stack_calls q
  | done => exact Nat.zero_le _

theorem project_eq (s : Stacks) (k : Bank) : project layout s k=s k := by
  change List.map id (s k)=s k
  exact List.map_id _

theorem seed (n : ℕ) (hn : n<13) (s : Stacks) (r : Register) :
    Ticks (TM2.step machine) (n+1) ⟨some (.seed ⟨n,hn⟩),r,s⟩
      ⟨some (.power (.lit (.take (.literal 1)))),r,
        update s expKey (List.replicate n ()++s expKey)⟩ := by
  induction n generalizing s with
  | zero =>
    have hU : update s expKey ([]++s expKey)=s := Function.update_eq_self _ _
    rw [List.replicate_zero,hU]
    exact ticks_one rfl
  | succ n ih =>
    let f := update s expKey (()::s expKey)
    have hS : TM2.step machine ⟨some (.seed ⟨n+1,hn⟩),r,s⟩=
        some (⟨some (.seed ⟨n,by omega⟩),r,f⟩ : Cfg) := rfl
    have hT := ih (by omega) f
    have hE : update f expKey (List.replicate n ()++f expKey)=
        update s expKey (List.replicate (n+1) ()++s expKey) := by
      have hF : f expKey=()::s expKey := Function.update_self _ _ _
      rw [hF]
      simp only [f,Function.update_idem]
      congr 1
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [hE] at hT
    exact .cons hS hT

theorem encoded_small_power {w a : ℕ} (e : Fin 13)
    (ha : a<2^w) (h0 : 0<a) (hp : a^e.val<2^w) (v : Register) :
    let side := RecipePowerLoopTM2.outputSide e.val false
    ∃ k≤price w e, Ticks (TM2.step machine) k (initial e (bits w a) v)
      ⟨none,some side,RecipePowerTM2.stackWords side [] (bits w a) (bits w (a^e.val))⟩ := by
  intro side
  let a' := bits w a
  let u := List.replicate e.val ()
  let s := RecipePowerTM2.stackWords false [] a' []
  have S := seed e.val e.isLt s v
  change Ticks _ _ (initial e a' v) ⟨_,_,update s expKey (u++[])⟩ at S
  have frame : update s expKey (u++[])=RecipePowerTM2.stackWords false u a' [] := by
    funext j
    rcases j with (j|j)
    · cases j <;> simp [expKey,Function.update,RecipePowerTM2.stackWords,RecipePowerLoopTM2.owned,s]
    · simp [expKey,Function.update,RecipePowerTM2.stackWords,s]
  rw [frame] at S
  obtain ⟨i,hi,I⟩ := RecipePowerTM2.encoded_source_power ha h0 hp v
  have hR : Related layout Phase.power (fun _ => .done) (RecipePowerTM2.initial u a' v)
      (⟨some (.power (.lit (.take (.literal 1)))),v,RecipePowerTM2.stackWords false u a' []⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    exact project_eq _ _
  obtain ⟨f,F,E,_⟩ := halt_to_next layout Phase.power (fun _ => .done)
    RecipePowerTM2.machine machine (fun _ => rfl) I hR
  have hF : f=RecipePowerTM2.stackWords side [] a' (bits w (a^e.val)) := by
    funext j
    have z := congrFun E j
    rw [project_eq] at z
    exact z
  have H : Ticks (TM2.step machine) 1 ⟨some .done,some side,f⟩ ⟨none,some side,f⟩ :=
    ticks_one rfl
  have h := ticks_join (ticks_join S F) H
  rw [hF] at h
  refine ⟨_,?_,h⟩
  unfold price RecipeExchangeSmallPower.price
  omega

end Patience.Orders.Query.RecipeExchangePowerTM2
