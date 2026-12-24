module
public import Patience.OrdersRecipeRecordGroupTM2
public import Patience.OrdersRecipeRecordGroupMachine

/-! # Actual standard repeated exchange records
Twelve finite group slots are processed in the exact source order:
12−m base groups then m raised groups. Child scratch is reused at each
return; the same physical unary level, template and payload remain. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeExchangeRecordTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Bank := RecipeRecordGroupTM2.Bank
abbrev Alphabet := RecipeRecordGroupTM2.Alphabet
abbrev Stacks := RecipeRecordGroupTM2.Stacks
abbrev Register := Option Bool
abbrev Payload := List TensorStreamGenerator.Symbol
abbrev level := RecipeRecordGroupTM2.level
abbrev template := RecipeRecordGroupTM2.template
abbrev out := RecipeRecordGroupTM2.out
inductive Phase
  | ready (b : Bool) (m n : Fin 13)
  | group (b : Bool) (m n : Fin 13) (p : RecipeRecordGroupTM2.Phase)
  | after (b : Bool) (m : Fin 13)
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev owned := RecipeRecordGroupTM2.owned

def layout : Layout Alphabet Alphabet := ⟨⟨id,fun _ _ h => h⟩,fun _ => Equiv.refl _⟩

def machine : Phase → Stmt
  | .ready b m n => if h : n.val=0 then .goto (fun _ => .after b m)
      else .goto (fun _ => .group b m ⟨n.val-1,by omega⟩ (RecipeRecordGroupTM2.startPhase b))
  | .group b m n p => relocate layout (Phase.group b m n) (fun _ => .ready b m n) (RecipeRecordGroupTM2.machine p)
  | .after false m => .goto (fun _ => .ready true m m)
  | .after true _ => .halt

def initial (m : Fin 13) (j : List Unit) (t : List Bool) (tail : Payload) (v : Register) : Cfg :=
  ⟨some (.ready false m ⟨12-m.val,by omega⟩),v,owned j t tail⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | group b m n p => rw [machine,relocate_calls];exact RecipeRecordGroupTM2.stack_calls p
  | ready b m n => simp only [machine];split <;> exact Nat.zero_le _
  | after b m => cases b <;> exact Nat.zero_le _

private theorem project_id (s : Stacks) : project layout s=s := by
  funext k
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem group_lift (b : Bool) (m n : Fin 13) {j : List Unit}
    {t : List Bool} {p q : Payload} {v r : Register} {k : ℕ}
    (h : Ticks (TM2.step RecipeRecordGroupTM2.machine) k
      (RecipeRecordGroupTM2.initial b j t p v) ⟨none,r,owned j t q⟩) :
    Ticks (TM2.step machine) k
      ⟨some (.group b m n (RecipeRecordGroupTM2.startPhase b)),v,owned j t p⟩
      ⟨some (.ready b m n),r,owned j t q⟩ := by
  obtain ⟨f,hF,hQ,_⟩ := halt_to_next layout (Phase.group b m n) (fun _ => .ready b m n)
    RecipeRecordGroupTM2.machine machine (fun _ => rfl) h
    (b := ⟨some (.group b m n (RecipeRecordGroupTM2.startPhase b)),v,owned j t p⟩)
    ⟨rfl,rfl,project_id _⟩
  rw [project_id] at hQ
  rwa [hQ] at hF

def group (b : Bool) (j : ℕ) := if b then raisedList j else baseList j
def groupPrice (b : Bool) (w j : ℕ) := if b then RecipeRecordGroupTM2.raisedPrice w j
  else RecipeRecordGroupTM2.basePrice w j
def repeatPrice (b : Bool) (w j n : ℕ) := n*(groupPrice b w j+1)+1
def price (w j : ℕ) (m : Fin 13) := repeatPrice false w j (12-m.val)+repeatPrice true w j m.val+2

theorem encoded_repeat (b : Bool) (m : Fin 13) {j w : ℕ} (t : List Bool) (ht : t.length=w+1)
    (tail : Payload) (hb : size (.paley (j+1))<2^(w+1)) (hr : size (.paley j)<2^(w+1))
    (n : ℕ) (hn : n≤12) (v : Register) :
    ∃ k≤repeatPrice b w j n,∃ r,Ticks (TM2.step machine) k
      ⟨some (.ready b m ⟨n,by omega⟩),v,owned (List.replicate j ()) t tail⟩
      ⟨some (.after b m),r,owned (List.replicate j ()) t
        (TensorStreamGenerator.input w (copiesOf n (group b j))++tail)⟩ := by
  let u := List.replicate j ()
  let p := TensorStreamGenerator.input w (group b j)
  induction n generalizing tail v with
  | zero =>
    refine ⟨1,by simp [repeatPrice],v,?_⟩
    simpa only [copiesOf,List.replicate_zero,List.flatten_nil,TensorStreamGenerator.input,List.nil_append] using
      (show Ticks (TM2.step machine) 1 ⟨some (.ready b m ⟨0,by decide⟩),v,owned u t tail⟩
        ⟨some (.after b m),v,owned u t tail⟩ from ticks_one rfl)
  | succ n ih =>
    let a : Fin 13 := ⟨n,by omega⟩
    have e : Ticks (TM2.step machine) 1 ⟨some (.ready b m ⟨n+1,by omega⟩),v,owned u t tail⟩
        ⟨some (.group b m a (RecipeRecordGroupTM2.startPhase b)),v,owned u t tail⟩ := ticks_one rfl
    have hg : ∃ k≤groupPrice b w j,∃ r,Ticks (TM2.step RecipeRecordGroupTM2.machine) k
        (RecipeRecordGroupTM2.initial b u t tail v) ⟨none,r,owned u t (p++tail)⟩ := by
      cases b
      · exact RecipeRecordGroupTM2.encoded_base t ht tail hb v
      · exact RecipeRecordGroupTM2.encoded_raised t ht tail hr v
    obtain ⟨k,hk,r,hK⟩ := hg
    have hG := group_lift b m a hK
    obtain ⟨l,hl,s,hL⟩ := ih (p++tail) (by omega) r
    have h := ticks_join (ticks_join e hG) hL
    have he : copiesOf (n+1) (group b j)=(group b j)++copiesOf n (group b j) := by
      simp only [copiesOf,List.replicate_succ,List.flatten_cons]
    refine ⟨1+k+l,?_,s,?_⟩
    · unfold repeatPrice at hl ⊢
      rw [Nat.succ_mul]
      omega
    · simpa only [he,RecipeRecordGroupMachine.source_input_append,List.append_assoc,p] using h

theorem encoded_exchange {j w : ℕ} (m : Fin 13) (t : List Bool) (ht : t.length=w+1)
    (tail : Payload) (hb : size (.paley (j+1))<2^(w+1)) (hr : size (.paley j)<2^(w+1))
    (v : Register) :
    ∃ k≤price w j m,∃ r,Ticks (TM2.step machine) k
      (initial m (List.replicate j ()) t tail v)
      ⟨none,r,owned (List.replicate j ()) t (TensorStreamGenerator.input w (exchangeList j m.val)++tail)⟩ := by
  let u := List.replicate j ()
  let p := TensorStreamGenerator.input w (copiesOf (12-m.val) (baseList j))++tail
  let q := TensorStreamGenerator.input w (copiesOf m.val (raisedList j))++p
  obtain ⟨k,hk,r,hK⟩ := encoded_repeat false m t ht tail hb hr (12-m.val) (by omega) v
  have e : Ticks (TM2.step machine) 1 ⟨some (.after false m),r,owned u t p⟩
      ⟨some (.ready true m m),r,owned u t p⟩ := ticks_one rfl
  obtain ⟨l,hl,s,hL⟩ := encoded_repeat true m t ht p hb hr m.val (by omega) r
  have stop : Ticks (TM2.step machine) 1 ⟨some (.after true m),s,owned u t q⟩
      ⟨none,s,owned u t q⟩ := ticks_one rfl
  have h := ticks_join (ticks_join (ticks_join hK e) hL) stop
  refine ⟨k+1+l+1,by unfold price;omega,s,?_⟩
  simpa only [initial,group,exchangeList,RecipeRecordGroupMachine.source_input_append,List.append_assoc,
    Bool.false_eq_true,ite_false,ite_true,p,q,u] using h

end Patience.Orders.Query.RecipeExchangeRecordTM2
