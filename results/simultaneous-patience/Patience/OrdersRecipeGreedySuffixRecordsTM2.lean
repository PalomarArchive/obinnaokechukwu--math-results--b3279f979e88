module
public import Patience.OrdersRecipeExchangeRecordTM2
public import Patience.OrdersRecipeDigitReadTM2
public import Patience.OrdersRecipeGreedySuffixRecordsMachine

/-! # Actual standard forward suffix expansion
Each physical digit is popped by bounded finite-symbol dispatch; its twelve
source groups are emitted on the same payload bank; the level increments
by one true unary push. At halt the digit bank and all child scratch are
empty and the original template remains on its original owner. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGreedySuffixRecordsTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev G := RecipeExchangeRecordTM2.Bank
abbrev Bank := G ⊕ Unit
instance : DecidableEq Bank := by
  let _ : DecidableEq G := RecipeRecordGroupTM2.instDecidableEqBank
  exact inferInstanceAs (DecidableEq (G ⊕ Unit))
abbrev Alphabet : Bank → Type
  | .inl k => RecipeExchangeRecordTM2.Alphabet k
  | .inr _ => Fin 13
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Register := Option Bool
abbrev Payload := List TensorStreamGenerator.Symbol
abbrev Digits := List (Fin 13)
abbrev level : Bank := .inl RecipeExchangeRecordTM2.level
abbrev template : Bank := .inl RecipeExchangeRecordTM2.template
abbrev out : Bank := .inl RecipeExchangeRecordTM2.out
abbrev digits : Bank := .inr ()
inductive Phase
  | ready
  | emit (p : RecipeExchangeRecordTM2.Phase)
  | advance
  | done
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def layout : Layout RecipeExchangeRecordTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩
def dispatch (m : Fin 13) : Phase := .emit (.ready false m ⟨12-m.val,by omega⟩)
def machine : Phase → Stmt
  | .ready => RecipeDigitReadTM2.read digits (Equiv.refl (Fin 13)) dispatch .done
  | .emit p => relocate layout Phase.emit (fun _ => .advance) (RecipeExchangeRecordTM2.machine p)
  | .advance => .push level (fun _ => ()) (.goto (fun _ => .ready))
  | .done => .halt

def owned (j : List Unit) (t : List Bool) (ds : Digits) (tail : Payload) : Stacks
  | .inl k => RecipeExchangeRecordTM2.owned j t tail k
  | .inr _ => ds
def initial (j : List Unit) (t : List Bool) (ds : Digits) (tail : Payload) (v : Register) : Cfg :=
  ⟨some .ready,v,owned j t ds tail⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤14 := by
  cases p with
  | ready => exact RecipeDigitReadTM2.read_calls ..
  | emit p => rw [machine,relocate_calls];exact (RecipeExchangeRecordTM2.stack_calls p).trans (by decide)
  | advance | done => decide

private theorem project_view (j : List Unit) (t : List Bool) (ds : Digits) (tail : Payload) :
    project layout (owned j t ds tail)=RecipeExchangeRecordTM2.owned j t tail := by
  funext k
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem update_digits (j : List Unit) (t : List Bool) (ds es : Digits) (tail : Payload) :
    update (owned j t ds tail) digits es=owned j t es tail := by
  funext k
  cases k <;> rfl

theorem digit_round (j : List Unit) (t : List Bool) (m : Fin 13) (ds : Digits)
    (tail : Payload) (v : Register) :
    Ticks (TM2.step machine) 1 (initial j t (m::ds) tail v)
      ⟨some (dispatch m),none,owned j t ds tail⟩ := by
  apply ticks_one
  simp only [TM2.step,initial,machine]
  rw [RecipeDigitReadTM2.read_found digits (Equiv.refl (Fin 13)) dispatch .done v
      (owned j t (m::ds) tail) m ds rfl,update_digits]
  rfl

theorem advance_round (j : List Unit) (t : List Bool) (ds : Digits) (tail : Payload) (v : Register) :
    Ticks (TM2.step machine) 1 ⟨some .advance,v,owned j t ds tail⟩
      (initial (()::j) t ds tail v) := by
  apply ticks_one
  simp only [TM2.step,machine,TM2.stepAux,initial]
  congr 1; congr 1
  funext k
  cases k with
  | inr k => cases k;rfl
  | inl k =>
    have h := congrFun (RecipeRecordGroupTM2.advance_level j t tail) k
    by_cases hk : k=RecipeExchangeRecordTM2.level
    · subst k; rfl
    · rw [Function.update_of_ne (fun e => hk (Sum.inl_injective e))]
      rw [Function.update_of_ne hk] at h
      exact h

private theorem exchange_round {j w : ℕ} (m : Fin 13) (t : List Bool) (ht : t.length=w+1)
    (ds : Digits) (tail : Payload) (hb : size (.paley (j+1))<2^(w+1))
    (hr : size (.paley j)<2^(w+1)) (v : Register) :
    ∃ k≤RecipeExchangeRecordTM2.price w j m,∃ r,Ticks (TM2.step machine) k
      ⟨some (dispatch m),v,owned (List.replicate j ()) t ds tail⟩
      ⟨some .advance,r,owned (List.replicate j ()) t ds (TensorStreamGenerator.input w (exchangeList j m.val)++tail)⟩ := by
  obtain ⟨k,hk,r,h⟩ := RecipeExchangeRecordTM2.encoded_exchange m t ht tail hb hr v
  have hs : Related layout Phase.emit (fun _ => .advance)
      (RecipeExchangeRecordTM2.initial m (List.replicate j ()) t tail v)
      (⟨some (dispatch m),v,owned (List.replicate j ()) t ds tail⟩ : Cfg) :=
    ⟨rfl,rfl,project_view ..⟩
  obtain ⟨f,hF,hQ,hFrame⟩ := halt_to_next layout Phase.emit (fun _ => .advance)
    RecipeExchangeRecordTM2.machine machine (fun _ => rfl) h hs
  have he : f=owned (List.replicate j ()) t ds (TensorStreamGenerator.input w (exchangeList j m.val)++tail) := by
    funext k
    cases k with
    | inl k =>
      have e := congrFun hQ k
      change List.map id (f (.inl k))=_ at e
      rw [List.map_id_fun] at e
      exact e
    | inr k => exact hFrame _ (by intro j e;cases e)
  rw [he] at hF
  exact ⟨k,hk,r,hF⟩

def price (w j : ℕ) : Digits → ℕ
  | [] => 2
  | m::d => 1+RecipeExchangeRecordTM2.price w j m+1+price w (j+1) d

theorem encoded_suffix (L R j : ℕ) (t : List Bool) (ht : t.length=W L R+1)
    (ds : Digits) (h : j+ds.length≤L) (tail : Payload) (v : Register) :
    let w := W L R
    ∃ k≤price w j ds,∃ r,Ticks (TM2.step machine) k
      (initial (List.replicate j ()) t ds tail v)
      ⟨none,r,owned (List.replicate (j+ds.length) ()) t []
        (TensorStreamGenerator.input w (RecipeGreedyTraceMachine.expand j ds)++tail)⟩ := by
  intro w
  induction ds generalizing j tail v with
  | nil =>
    have e : TM2.step machine (initial (List.replicate j ()) t [] tail v)=
        some ⟨some .done,none,owned (List.replicate j ()) t [] tail⟩ := by
      simp only [initial,TM2.step,machine]
      rw [RecipeDigitReadTM2.read_empty digits (Equiv.refl (Fin 13)) dispatch .done v
        (owned (List.replicate j ()) t [] tail) rfl]
    refine ⟨2,le_rfl,none,?_⟩
    simpa only [List.length_nil,Nat.add_zero,RecipeGreedyTraceMachine.expand,
      TensorStreamGenerator.input,List.nil_append] using
      (show Ticks (TM2.step machine) 2 (initial (List.replicate j ()) t [] tail v)
        ⟨none,none,owned (List.replicate j ()) t [] tail⟩ from .cons e (ticks_one rfl))
  | cons m ds ih =>
    let u := List.replicate j ()
    let p := TensorStreamGenerator.input w (exchangeList j m.val)++tail
    have hj : j+1≤L := by rw [List.length_cons] at h;omega
    have hd : j+1+ds.length≤L := by rw [List.length_cons] at h;omega
    obtain ⟨hb,hr⟩ := RecipeGreedySuffixRecordsMachine.paley_size_fit L R j hj
    have e₁ := digit_round u t m ds tail v
    obtain ⟨k,hk,r,hK⟩ := exchange_round m t ht ds tail hb hr none
    have e₂ := advance_round u t ds p r
    obtain ⟨l,hl,s,hL⟩ := ih (j+1) hd p r
    have H := ticks_join (ticks_join (ticks_join e₁ hK) e₂) hL
    change k≤RecipeExchangeRecordTM2.price w j m at hk
    refine ⟨1+k+1+l,by unfold price;omega,s,?_⟩
    simpa only [w,u,p,RecipeGreedyTraceMachine.expand,RecipeRecordGroupMachine.source_input_append,
      List.append_assoc,List.length_cons,show j+1+ds.length=j+(ds.length+1) by omega] using H

end Patience.Orders.Query.RecipeGreedySuffixRecordsTM2
