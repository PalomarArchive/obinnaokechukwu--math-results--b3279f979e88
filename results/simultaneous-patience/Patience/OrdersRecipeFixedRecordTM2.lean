module
public import Patience.OrdersRecipeFixedRecordMachine
public import Patience.OrdersRecipeFactorRecordWriterTM2

/-! # Exact standard fixed factor record emission
The stored width template remains on the same bank while the genuine
literal-two or literal-thirty-six machine builds the word; the actual
word bank is then consumed by the literal record writer. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeFixedRecordTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls)

abbrev Tag := FixedFactorMachine.Tag
abbrev Register := ConditionalTM2.Register
inductive Bank | template | saved | reverse | size | degree | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .degree => Unit
  | .out => TensorStreamGenerator.Symbol
  | _ => Bool

noncomputable instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .degree => inferInstanceAs (Fintype Unit)
  | .out => Fintype.ofFinite TensorStreamGenerator.Symbol
  | .template | .saved | .reverse | .size => inferInstanceAs (Fintype Bool)

inductive Phase
  | two (p : SpanWordTransformTM2.Phase)
  | thirtySix (p : RecipeLiteral36TM2.Phase)
  | write (p : RecipeFactorRecordWriterTM2.Phase)
  | done

private theorem literalFinite : Finite RecipeLiteral36TM2.Phase := by
  let f : RecipeLiteral36TM2.Phase → Fin 4 × (Bool ⊕ SpanWordTransformTM2.Phase) :=
    fun
    | .take => (0,.inl false) | .save b => (1,.inl b) | .emit => (2,.inl false)
    | .scan p => (3,.inr p) | .done => (3,.inl false)
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])
instance : Finite Phase := by
  let _ := literalFinite
  let f : Phase → SpanWordTransformTM2.Phase ⊕
    (RecipeLiteral36TM2.Phase ⊕ (RecipeFactorRecordWriterTM2.Phase ⊕ Unit)) :=
    fun
    | .two p => .inl p
    | .thirtySix p => .inr (.inl p)
    | .write p => .inr (.inr (.inl p))
    | .done => .inr (.inr (.inr ()))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)
def literalSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .template | .save => .saved | .rev => .reverse | .out => .size
def writerSlot : RecipeFactorRecordWriterTM2.Bank → Bank
  | .size => .size | .degree => .degree | .out => .out
def literalLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨literalSlot,by intro a b h; cases a <;> cases b <;> simp_all [literalSlot]⟩,fun k => by cases k <;> exact Equiv.refl Bool⟩
def writerLayout : Layout RecipeFactorRecordWriterTM2.Alphabet Alphabet :=
  ⟨⟨writerSlot,by intro a b h; cases a <;> cases b <;> simp_all [writerSlot]⟩,fun k => by cases k <;> first | exact Equiv.refl Bool | exact Equiv.refl Unit | exact Equiv.refl TensorStreamGenerator.Symbol⟩

def machine : Phase → Stmt
  | .two p => relocate literalLayout Phase.two (fun _ => .write (.tag (.fixed .two))) (SpanWordTransformTM2.machine p)
  | .thirtySix p => relocate literalLayout Phase.thirtySix (fun _ => .write (.tag (.fixed .thirtySix))) (RecipeLiteral36TM2.machine p)
  | .write p => relocate writerLayout Phase.write (fun _ => .done) (RecipeFactorRecordWriterTM2.machine p)
  | .done => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | two p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | thirtySix p => rw [machine,relocate_calls]; exact RecipeLiteral36TM2.stack_calls p
  | write p => rw [machine,relocate_calls]; exact RecipeFactorRecordWriterTM2.stack_calls p
  | done => exact Nat.zero_le _

structure Values where
  template : List Bool := []
  size : List Bool := []
  out : List TensorStreamGenerator.Symbol := []

def owned (s : Values) : Stacks
  | .template => s.template | .size => s.size | .out => s.out
  | _ => []
def startPhase : Tag → Phase
  | .two => .two (.take (.literal 2))
  | .thirtySix => .thirtySix .take
def input (tag : Tag) (t : List Bool) (tail : List TensorStreamGenerator.Symbol) (v : Register) : Cfg :=
  ⟨some (startPhase tag),v,owned ⟨t,[],tail⟩⟩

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





theorem literal_round (tag : Tag) (s : Values) (v : Register) (he : s.size=[]) :
    ∃ n≤7*s.template.length+5, ∃ r,
      Ticks (TM2.step machine) n ⟨some (startPhase tag),v,owned s⟩
        ⟨some (.write (.tag (.fixed tag))),r,
          owned {s with size := bits s.template.length (size (RecipeFixedRecordMachine.sourceFactor tag))}⟩ := by
  cases tag
  · obtain ⟨k,hk,r,h⟩ := SpanWordTransformTM2.encoded_literal 2 s.template v
    refine ⟨k,by omega,r,?_⟩
    apply linked_exact literalLayout Phase.two (fun _ => .write (.tag (.fixed .two)))
      SpanWordTransformTM2.machine (fun _ => rfl)
    · convert h using 1 <;> (congr 1; funext b; cases b <;>
        simp [project,literalLayout,literalSlot,owned,SpanWordTransformTM2.bank,
          SpanWordTransformMachine.start,RecipeFixedRecordMachine.sourceFactor,size,he] <;>
        (change List.map id _ = _; rw [List.map_id_fun]; rfl))
    · intro j hj
      cases j <;> first | rfl | (exfalso; exact hj .out rfl)
  · obtain ⟨k,hk,r,h⟩ := RecipeLiteral36TM2.encoded_literal36 s.template v
    refine ⟨k,hk,r,?_⟩
    apply linked_exact literalLayout Phase.thirtySix (fun _ => .write (.tag (.fixed .thirtySix)))
      RecipeLiteral36TM2.machine (fun _ => rfl)
    · convert h using 1 <;> (congr 1; funext b; cases b <;>
        simp [project,literalLayout,literalSlot,owned,SpanWordTransformTM2.bank,
          RecipeFixedRecordMachine.sourceFactor,size,he] <;>
        (change List.map id _ = _; rw [List.map_id_fun]; rfl))
    · intro j hj
      cases j <;> first | rfl | (exfalso; exact hj .out rfl)

theorem writer_round (tag : Tag) (s : Values) (w : ℕ) (v : Register)
    (hs : s.size=bits (w+1) (size (RecipeFixedRecordMachine.sourceFactor tag))) :
    ∃ n≤2*(w+1)+6, ∃ r,
      Ticks (TM2.step machine) n ⟨some (.write (.tag (.fixed tag))),v,owned s⟩
        ⟨some .done,r,owned {s with size := [],out := TensorStreamGenerator.inputRecord w (RecipeFixedRecordMachine.sourceFactor tag)++s.out}⟩ := by
  let f := RecipeFixedRecordMachine.sourceFactor tag
  have hd : FactorDispatchMachine.degree f=[] := by cases tag <;> rfl
  have hg : FactorDispatchMachine.tag f=.fixed tag := by cases tag <;> rfl
  obtain ⟨k,hk,r,h⟩ := RecipeFactorRecordWriterTM2.encoded_inputRecord w f s.out v
  rw [hd,hg] at h
  rw [hd] at hk
  refine ⟨k,by simpa using hk,r,?_⟩
  apply linked_exact writerLayout Phase.write (fun _ => .done) RecipeFactorRecordWriterTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,writerLayout,writerSlot,owned,RecipeFactorRecordWriterTM2.bank,RecipeFactorRecordWriter.start,hs,f])
    all_goals first | (change List.map id _ = _; rw [List.map_id_fun]; rfl) |
      (change List.map id _ ++ List.map id _ = _; rw [List.map_id_fun]; rfl)
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .size rfl) | (exfalso; exact hj .out rfl)

theorem encoded_fixed_record (tag : Tag) {w : ℕ} (t : List Bool) (ht : t.length=w+1)
    (tail : List TensorStreamGenerator.Symbol) (v : Register) :
    ∃ n≤9*(w+1)+12, ∃ r,
      Ticks (TM2.step machine) n (input tag t tail v)
        ⟨none,r,owned ⟨t,[],TensorStreamGenerator.inputRecord w (RecipeFixedRecordMachine.sourceFactor tag)++tail⟩⟩ := by
  let s₀ : Values := ⟨t,[],tail⟩
  let s₁ : Values := ⟨t,bits (w+1) (size (RecipeFixedRecordMachine.sourceFactor tag)),tail⟩
  let s₂ : Values := ⟨t,[],TensorStreamGenerator.inputRecord w (RecipeFixedRecordMachine.sourceFactor tag)++tail⟩
  obtain ⟨j,hj,r₁,h₁⟩ := literal_round tag s₀ v rfl
  have h₁' : Ticks (TM2.step machine) j (input tag t tail v)
      ⟨some (.write (.tag (.fixed tag))),r₁,owned s₁⟩ := by
    simpa only [s₀,s₁,input,ht] using h₁
  obtain ⟨k,hk,r₂,h₂⟩ := writer_round tag s₁ w r₁ rfl
  have h₂' : Ticks (TM2.step machine) k ⟨some (.write (.tag (.fixed tag))),r₁,owned s₁⟩
      ⟨some .done,r₂,owned s₂⟩ := h₂
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,r₂,owned s₂⟩ ⟨none,r₂,owned s₂⟩ := ticks_one rfl
  simp only [s₀,ht] at hj
  exact ⟨j+k+1,by omega,r₂,ticks_join (ticks_join h₁' h₂') stop⟩

end Patience.Orders.Query.RecipeFixedRecordTM2
