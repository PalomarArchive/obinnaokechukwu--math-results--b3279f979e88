module
public import Patience.OrdersRecipeFixedRecordTM2
public import Patience.OrdersRecipeTwoPrefixRecordsMachine
public import Patience.OrdersRecipeRecordGroupMachine

/-! # Emit the actual two-factor prefix from both unary count banks
The false owner is drained before the true owner. The order of identical
two-records is independent of which bank held the count; no existential
selector bit or pre-combined unary count is supplied to the machine. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTwoPrefixTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls)

abbrev Register := ConditionalTM2.Register
inductive Bank | exp0 | exp1 | fixed (b : RecipeFixedRecordTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .exp0 | .exp1 => Unit
  | .fixed b => RecipeFixedRecordTM2.Alphabet b
noncomputable instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .exp0 | .exp1 => inferInstanceAs (Fintype Unit)
  | .fixed b => RecipeFixedRecordTM2.bankSymbols b

inductive Phase
  | ready (a : Bool)
  | emit (a : Bool) (p : RecipeFixedRecordTM2.Phase)
  | done
instance : Finite Phase := by
  let f : Phase → Bool ⊕ ((Bool × RecipeFixedRecordTM2.Phase) ⊕ Unit) :=
    fun
    | .ready a => .inl a
    | .emit a p => .inr (.inl (a,p))
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)
def fixedLayout : Layout RecipeFixedRecordTM2.Alphabet Alphabet :=
  ⟨⟨Bank.fixed,fun _ _ h => Bank.fixed.inj h⟩,fun _ => Equiv.refl _⟩
def after : Bool → Phase
  | false => .ready true
  | true => .done
def machine : Phase → Stmt
  | .ready false => .pop .exp0 (fun _ x => x.map fun _ => true)
      (.goto (fun | none => after false | some _ => .emit false (RecipeFixedRecordTM2.startPhase .two)))
  | .ready true => .pop .exp1 (fun _ x => x.map fun _ => true)
      (.goto (fun | none => after true | some _ => .emit true (RecipeFixedRecordTM2.startPhase .two)))
  | .emit a p => relocate fixedLayout (Phase.emit a) (fun _ => .ready a) (RecipeFixedRecordTM2.machine p)
  | .done => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | ready a => cases a <;> exact le_rfl
  | emit a p => rw [machine,relocate_calls]; exact RecipeFixedRecordTM2.stack_calls p
  | done => exact Nat.zero_le _

structure Values where
  e0 : List Unit
  e1 : List Unit
  template : List Bool
  out : List TensorStreamGenerator.Symbol

def owned (s : Values) : Stacks
  | .exp0 => s.e0 | .exp1 => s.e1
  | .fixed b => RecipeFixedRecordTM2.owned ⟨s.template,[],s.out⟩ b

def frame (a : Bool) (u spare : List Unit) (t : List Bool) (tail : List TensorStreamGenerator.Symbol) : Values :=
  if a then ⟨spare,u,t,tail⟩ else ⟨u,spare,t,tail⟩

def input (e0 e1 : List Unit) (t : List Bool) (tail : List TensorStreamGenerator.Symbol) (v : Register) : Cfg :=
  ⟨some (.ready false),v,owned ⟨e0,e1,t,tail⟩⟩

private theorem linked_exact {B L : Type} [DecidableEq B] {Γ : B → Type}
    (e : Layout Γ Alphabet) (tag : L → Phase) (finish : Register → Phase)
    (child : L → TM2.Stmt Γ L Register)
    (hCode : ∀ pc, machine (tag pc)=relocate e tag finish (child pc))
    {p : L} {v v' : Register} {s s' : Values} {n : ℕ}
    (h : Ticks (TM2.step child) n
      ⟨some p,v,project e (owned s)⟩ ⟨none,v',project e (owned s')⟩)
    (hf : ∀ j, (∀ k, j≠e.slot k) → owned s' j=owned s j) :
    Ticks (TM2.step machine) n ⟨some (tag p),v,owned s⟩
      ⟨some (finish v'),v',owned s'⟩ := by
  obtain ⟨t,ht,hProj,hFrame⟩ := halt_to_next e tag finish child machine hCode h
    (b := ⟨some (tag p),v,owned s⟩) ⟨rfl,rfl,rfl⟩
  have hS : t=owned s' := by
    funext j
    by_cases hmem : ∃ k, j=e.slot k
    · obtain ⟨k,rfl⟩ := hmem
      have hh := congrFun hProj k
      exact (List.map_injective_iff.mpr (e.symbols k).symm.injective) hh
    · have hne : ∀ k, j≠e.slot k := fun k hk => hmem ⟨k,hk⟩
      exact (hFrame _ hne).trans (hf _ hne).symm
  simpa only [hS] using ht





theorem empty_step (a : Bool) (spare : List Unit) (t : List Bool) (tail : List TensorStreamGenerator.Symbol) (v : Register) :
    Ticks (TM2.step machine) 1 ⟨some (.ready a),v,owned (frame a [] spare t tail)⟩
      ⟨some (after a),none,owned (frame a [] spare t tail)⟩ := by
  apply ticks_one
  cases a <;> simp only [TM2.step,machine,TM2.stepAux,frame,owned,Option.some.injEq]
  all_goals congr 1; funext k; cases k <;> rfl

theorem token_step (a : Bool) (u spare : List Unit) (t : List Bool) (tail : List TensorStreamGenerator.Symbol) (v : Register) :
    Ticks (TM2.step machine) 1 ⟨some (.ready a),v,owned (frame a (()::u) spare t tail)⟩
      ⟨some (.emit a (RecipeFixedRecordTM2.startPhase .two)),some true,owned (frame a u spare t tail)⟩ := by
  apply ticks_one
  cases a <;> simp only [TM2.step,machine,TM2.stepAux,frame,owned,Option.some.injEq]
  all_goals congr 1; funext k; cases k <;> rfl

theorem emit_round (a : Bool) (s : Values) (w : ℕ) (ht : s.template.length=w+1) (v : Register) :
    ∃ n≤9*(w+1)+12, ∃ r, Ticks (TM2.step machine) n
      ⟨some (.emit a (RecipeFixedRecordTM2.startPhase .two)),v,owned s⟩
      ⟨some (.ready a),r,owned {s with out := TensorStreamGenerator.inputRecord w .two++s.out}⟩ := by
  obtain ⟨k,hk,r,h⟩ := RecipeFixedRecordTM2.encoded_fixed_record .two s.template ht s.out v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact fixedLayout (Phase.emit a) (fun _ => .ready a) RecipeFixedRecordTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b)
    all_goals change List.map id _ = _; rw [List.map_id_fun]; rfl
  · intro j hj
    cases j with
    | exp0 | exp1 => rfl
    | fixed k => exact False.elim (hj k rfl)

theorem run_bank (a : Bool) (u spare : List Unit) (w : ℕ) (t : List Bool) (ht : t.length=w+1)
    (tail : List TensorStreamGenerator.Symbol) (v : Register) :
    ∃ n≤u.length*(9*(w+1)+13)+1, ∃ r, Ticks (TM2.step machine) n
      ⟨some (.ready a),v,owned (frame a u spare t tail)⟩
      ⟨some (after a),r,owned (frame a [] spare t
        (TensorStreamGenerator.input w (List.replicate u.length Factor.two)++tail))⟩ := by
  induction u generalizing tail v with
  | nil => exact ⟨1,by simp,none,empty_step a spare t tail v⟩
  | cons x u ih =>
    cases x
    let s := frame a u spare t tail
    let p := TensorStreamGenerator.inputRecord w .two++tail
    have hT : s.template.length=w+1 := by cases a <;> exact ht
    obtain ⟨k,hk,r,h⟩ := emit_round a s w hT (some true)
    have hs : {s with out := TensorStreamGenerator.inputRecord w .two++s.out}=frame a u spare t p := by
      cases a <;> rfl
    rw [hs] at h
    obtain ⟨j,hj,z,hj'⟩ := ih p r
    have h₀ := token_step a u spare t tail v
    have h' := ticks_join (ticks_join h₀ h) hj'
    refine ⟨1+k+j,?_,z,?_⟩
    · rw [List.length_cons,Nat.succ_mul]; omega
    · simpa only [s,p,List.length_cons,List.replicate_succ,TensorStreamGenerator.input,List.append_assoc] using h'

def price (w e : ℕ) := e*(9*(w+1)+13)+3

theorem encoded_prefix (e0 e1 : List Unit) {w : ℕ} (t : List Bool) (ht : t.length=w+1)
    (tail : List TensorStreamGenerator.Symbol) (v : Register) :
    ∃ n≤price w (e0.length+e1.length), ∃ r,
      Ticks (TM2.step machine) n (input e0 e1 t tail v)
        ⟨none,r,owned ⟨[],[],t,
          TensorStreamGenerator.input w (List.replicate (e0.length+e1.length) Factor.two)++tail⟩⟩ := by
  let p := TensorStreamGenerator.input w (List.replicate e0.length Factor.two)++tail
  obtain ⟨i,hi,r,h⟩ := run_bank false e0 e1 w t ht tail v
  obtain ⟨j,hj,z,hj'⟩ := run_bank true e1 [] w t ht p r
  let q := TensorStreamGenerator.input w (List.replicate e1.length Factor.two)++p
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,z,owned ⟨[],[],t,q⟩⟩
      ⟨none,z,owned ⟨[],[],t,q⟩⟩ := ticks_one rfl
  have h' := ticks_join (ticks_join h hj') stop
  refine ⟨i+j+1,?_,z,?_⟩
  · unfold price; rw [Nat.add_mul]; omega
  · simpa only [input,frame,after,Bool.false_eq_true,ite_false,ite_true,q,p,List.replicate_add,
      RecipeRecordGroupMachine.source_input_append,List.append_assoc] using h'

end Patience.Orders.Query.RecipeTwoPrefixTM2
