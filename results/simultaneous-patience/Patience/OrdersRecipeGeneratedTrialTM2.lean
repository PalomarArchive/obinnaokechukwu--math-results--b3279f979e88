module
public import Patience.OrdersRecipeExchangeResetTM2
public import Patience.OrdersRecipeGreedyTrialArithmeticTM2
public import Patience.OrdersRecipeGeneratedGreedyTrial

/-! # Physically generated source candidate trial, from the original operands

The candidate generated from the unary level and finite digit is
passed in place to the checked two-product trial. All retired
banks are empty before return; no reset operation is implicit. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGeneratedTrialTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Gen := RecipeGeneratedExchangeTM2.Bank
abbrev Test := RecipeGreedyTrialArithmeticTM2.Bank
abbrev Bank := Gen ⊕ Test

set_option synthInstance.maxSize 8192 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Gen ⊕ Test))

abbrev Alphabet : Bank → Type
  | .inl k => RecipeGeneratedExchangeTM2.Alphabet k
  | .inr _ => Bool
abbrev Register := RecipeGreedyTrialArithmeticTM2.Register
abbrev Stacks := ∀ k : Bank, List (Alphabet k)
inductive Phase
  | generate (q : RecipeExchangeResetTM2.Phase)
  | trial (q : RecipeGreedyTrialArithmeticTM2.Phase)
  | done
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev exKey : Gen := RecipeExchangeResetTM2.outKey

def generatedLayout : Layout RecipeGeneratedExchangeTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def trialSlot : Test → Bank
  | .exchange => .inl exKey
  | k => .inr k

def trialLayout : Layout RecipeGreedyTrialArithmeticTM2.Alphabet Alphabet :=
  ⟨⟨trialSlot,by intro k l h;cases k <;> cases l <;> simp_all [trialSlot]⟩,
    fun k => match k with
      | .cap | .prefixWord | .exchange | .reserve | .product | .total | .prod _ | .comp _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .generate q => relocate generatedLayout Phase.generate (fun _ => .trial (.first (.wire .read)))
      (RecipeExchangeResetTM2.machine q)
  | .trial q => relocate trialLayout Phase.trial (fun _ => .done) (RecipeGreedyTrialArithmeticTM2.machine q)
  | .done => .halt

def owned (s : RecipeGeneratedExchangeTM2.Stacks) (t : RecipeGreedyTrialArithmeticTM2.Stacks) : Stacks
  | .inl k => s k
  | .inr k => t k

def initial (e : Fin 13) (j : List Unit) (tpl R C Z : List Bool) (v : Register) : Cfg :=
  ⟨(RecipeExchangeResetTM2.initial e j tpl v).l.map Phase.generate,v,
    owned (RecipeExchangeResetTM2.initial e j tpl v).stk
      (RecipeGreedyTrialArithmeticTM2.owned R C [] Z [] [])⟩

def finished (j : List Unit) (tpl R C Z : List Bool) : Stacks :=
  owned (RecipeExchangeResetTM2.finished j tpl []) (RecipeGreedyTrialArithmeticTM2.owned R C [] Z [] [])

theorem initial_frame (e : Fin 13) (j : List Unit) (tpl R C Z : List Bool) (v : Register) :
    (initial e j tpl R C Z v).stk=finished j tpl R C Z := by
  funext k
  rcases k with (k|k)
  · rcases k with (((k|(k|(k|k)))|(k|k))|(((k|(k|(k|k)))|(k|k))|((k|k)|((k|k)|(k|k)))))
    all_goals cases k <;> rfl
  · rfl

def price (j w : ℕ) (e : Fin 13) := RecipeExchangeResetTM2.price j w e+RecipeGreedyTrialArithmeticTM2.price w+1

theorem stack_calls (q : Phase) : stackCalls (machine q)≤1 := by
  cases q with
  | generate q => rw [machine,relocate_calls]; exact RecipeExchangeResetTM2.stack_calls q
  | trial q => rw [machine,relocate_calls]; exact RecipeGreedyTrialArithmeticTM2.stack_calls q
  | done => exact Nat.zero_le _

private theorem genView (s : Stacks) (k : Gen) : project generatedLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private def testView (s : Stacks) : Test → List Bool
  | .exchange => s (.inl exKey)
  | k => s (.inr k)

private theorem trialView (s : Stacks) (k : Test) : project trialLayout s k=testView s k := by
  cases k <;> (change List.map id _=_; rw [List.map_id_fun];rfl)

private theorem gen_except (j : List Unit) (tpl x : List Bool) (k : Gen) (h : k≠exKey) :
    RecipeExchangeResetTM2.finished j tpl x k=RecipeExchangeResetTM2.finished j tpl [] k := by
  rcases k with (((k|(k|(k|k)))|(k|k))|(((k|(k|(k|k)))|(k|k))|((k|k)|((k|k)|(k|k)))))
  all_goals cases k <;> first | exact False.elim (h rfl) | rfl

theorem encoded_candidate {w R c z j : ℕ} (e : Fin 13) (tpl : List Bool) (ht : tpl.length=w)
    (hR : R<2^w) (hc : 0<c) (hz : 0<z)
    (ha : baseFactor j<2^w) (hb : raisedFactor j<2^w) (h : c*exchange j e.val*z<2^w)
    (v : Register) :
    ∃ k≤price j w e,
      Ticks (TM2.step machine) k
        (initial e (List.replicate j ()) tpl (bits w R) (bits w c) (bits w z) v)
        ⟨none,some (decide (c*exchange j e.val*z≤R)),
          finished (List.replicate j ()) tpl (bits w R) (bits w c) (bits w z)⟩ := by
  let u := List.replicate j ()
  let R' := bits w R
  let C := bits w c
  let Z := bits w z
  let q := exchange j e.val
  let Q := bits w q
  let flag := decide (c*q*z≤R)
  have hq : 0<q := by unfold q exchange baseFactor raisedFactor; positivity
  have hq' : (exchangeCode j e.val).val<2^w := by
    rw [exchangeCode_val]
    exact ((Nat.le_mul_of_pos_left q hc).trans (Nat.le_mul_of_pos_right (c*q) hz)).trans_lt h
  obtain ⟨i,hi,r,I⟩ := RecipeExchangeResetTM2.encoded_reset tpl ht e ha hb hq' v
  rw [exchangeCode_val] at I
  have R0 : Related generatedLayout Phase.generate (fun _ => .trial (.first (.wire .read)))
      (RecipeExchangeResetTM2.initial e u tpl v) (initial e u tpl R' C Z v) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [genView];rfl
  obtain ⟨f,F,FP,FF⟩ := halt_to_next generatedLayout Phase.generate (fun _ => .trial (.first (.wire .read)))
    RecipeExchangeResetTM2.machine machine (fun _ => rfl) I R0
  have fGen (k : Gen) : f (.inl k)=RecipeExchangeResetTM2.finished u tpl Q k := by
    have e := congrFun FP k
    rwa [genView] at e
  have fTest (k : Test) : f (.inr k)=RecipeGreedyTrialArithmeticTM2.owned R' C [] Z [] [] k :=
    FF _ (by intro j h;cases h)
  obtain ⟨l,hl,L⟩ := RecipeGreedyTrialArithmeticTM2.encoded_trial hR hc hq hz h r
  have R1 : Related trialLayout Phase.trial (fun _ => .done)
      (RecipeGreedyTrialArithmeticTM2.input R' C Q Z r) (⟨some (.trial (.first (.wire .read))),r,f⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k; rw [trialView]
    cases k with
    | exchange => exact fGen exKey
    | _ => exact fTest _
  obtain ⟨s,S,SP,SF⟩ := halt_to_next trialLayout Phase.trial (fun _ => .done)
    RecipeGreedyTrialArithmeticTM2.machine machine (fun _ => rfl) L R1
  have hF : s=finished u tpl R' C Z := by
    funext k
    rcases k with (k|k)
    · by_cases h : k=exKey
      · subst k
        have z := congrFun SP RecipeGreedyTrialArithmeticTM2.Bank.exchange
        rwa [trialView] at z
      · have fn := SF (.inl k) (by
          intro j e;cases j <;> first | exact h (Sum.inl_injective e) | cases e)
        exact (fn.trans (fGen k)).trans (gen_except u tpl Q k h)
    · by_cases h : k=.exchange
      · subst k
        exact (SF _ (by intro j e;cases j <;> cases e)).trans (fTest _)
      · have z := congrFun SP k
        rw [trialView] at z
        cases k <;> first | exact z | exact False.elim (h rfl)
  rw [hF] at S
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,some flag,finished u tpl R' C Z⟩
      ⟨none,some flag,finished u tpl R' C Z⟩ := ticks_one rfl
  exact ⟨_,by unfold price; omega,ticks_join (ticks_join F S) stop⟩

theorem encoded_trialPrepared (L R c j z : ℕ) (e : Fin 13) (tpl : List Bool) (ht : tpl.length=W L R)
    (hc : 0<c) (hz : 0<z) (hj : j+1≤L) (h : c*baseFactor j^12*z≤R) (v : Register) :
    let w := W L R
    ∃ k≤price j w e,
      Ticks (TM2.step machine) k
        (initial e (List.replicate j ()) tpl (bits w R) (bits w c) (bits w z) v)
        ⟨none,some (trialPrepared L R c j z e.val).1,
          finished (List.replicate j ()) tpl (bits w R) (bits w c) (bits w z)⟩ := by
  obtain ⟨ha,hb⟩ := RecipeGeneratedExchange.source_factor_fits L R j hj
  have hm : e.val≤12 := by omega
  have hfit := (candidate_width h e.val hm).trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (show inputLength R+12≤W L R by unfold W; omega))
  rw [(trialPrepared_spec L R c j z e.val hc hz hj hm h).1]
  exact encoded_candidate e tpl ht (capWidth L R) hc hz ha hb hfit v

end Patience.Orders.Query.RecipeGeneratedTrialTM2
