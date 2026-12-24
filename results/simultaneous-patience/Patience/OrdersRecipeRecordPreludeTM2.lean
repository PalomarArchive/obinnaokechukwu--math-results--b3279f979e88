module
public import Patience.OrdersRecipeTwoPrefixTM2
public import Patience.OrdersRecipeDigitReverseTM2
public import Patience.OrdersCapWidthTM2

/-! # Standard physical record-stream prelude
Copy the original template by the actual preserving word scan so the
caller retains its owner. Widen the copied template, drain both exponent
banks into the prefix payload, then reverse the actual selected-digit
tape. The forward digit owner and accumulated payload are ready for the
real suffix emitter; the retained original template never moves again. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeRecordPreludeTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls)

abbrev Register := ConditionalTM2.Register
inductive Bank
  | template | copy | copySave | copyRev | wide | widthScratch | widthCount
  | exp0 | exp1 | reverseDigits | forwardDigits | out
  | prefixFixed (b : RecipeFixedRecordTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .widthCount | .exp0 | .exp1 => Unit
  | .reverseDigits | .forwardDigits => Fin 13
  | .out => TensorStreamGenerator.Symbol
  | .prefixFixed b => RecipeFixedRecordTM2.Alphabet b
  | _ => Bool
noncomputable instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .widthCount | .exp0 | .exp1 => inferInstanceAs (Fintype Unit)
  | .reverseDigits | .forwardDigits => inferInstanceAs (Fintype (Fin 13))
  | .out => Fintype.ofFinite TensorStreamGenerator.Symbol
  | .prefixFixed b => RecipeFixedRecordTM2.bankSymbols b
  | .template | .copy | .copySave | .copyRev | .wide | .widthScratch => inferInstanceAs (Fintype Bool)

inductive Phase
  | copy (p : SpanWordTransformTM2.Phase)
  | width (p : CapWidthTM2.Phase)
  | prefix (p : RecipeTwoPrefixTM2.Phase)
  | reverse (p : RecipeDigitReverseTM2.Phase)
  | done
instance : Finite Phase := by
  let f : Phase → SpanWordTransformTM2.Phase ⊕ (CapWidthTM2.Phase ⊕
      (RecipeTwoPrefixTM2.Phase ⊕ (RecipeDigitReverseTM2.Phase ⊕ Unit))) :=
    fun
    | .copy p => .inl p
    | .width p => .inr (.inl p)
    | .prefix p => .inr (.inr (.inl p))
    | .reverse p => .inr (.inr (.inr (.inl p)))
    | .done => .inr (.inr (.inr (.inr ())))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

def copySlot : SpanWordTransformTM2.Bank → Bank
  | .src => .template | .save => .copySave | .rev => .copyRev | .out => .copy
def widthSlot : CapWidthTM2.Bank → Bank
  | .source => .copy | .scratch => .widthScratch | .output => .wide | .count => .widthCount
def prefixSlot : RecipeTwoPrefixTM2.Bank → Bank
  | .exp0 => .exp0 | .exp1 => .exp1
  | .fixed .template => .wide | .fixed .out => .out | .fixed b => .prefixFixed b
def reverseSlot : RecipeDigitReverseTM2.Bank → Bank
  | .input => .reverseDigits | .output => .forwardDigits

def copyLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨copySlot,by intro a b h; cases a <;> cases b <;> simp_all [copySlot]⟩,fun k => by cases k <;> exact Equiv.refl Bool⟩
def widthLayout : Layout CapWidthTM2.Alphabet Alphabet :=
  ⟨⟨widthSlot,by intro a b h; cases a <;> cases b <;> simp_all [widthSlot]⟩,fun k => by cases k <;> first | exact Equiv.refl Bool | exact Equiv.refl Unit⟩
def prefixLayout : Layout RecipeTwoPrefixTM2.Alphabet Alphabet :=
  ⟨⟨prefixSlot,by
    intro a b h
    cases a <;> cases b <;> simp_all [prefixSlot]
    all_goals first | (rename_i a b;cases a <;> cases b <;> simp_all) |
      (rename_i a;cases a <;> simp_all)⟩,
    fun k => by cases k with
      | exp0 | exp1 => exact Equiv.refl Unit
      | fixed b => cases b <;> first | exact Equiv.refl Bool | exact Equiv.refl Unit | exact Equiv.refl TensorStreamGenerator.Symbol⟩
def reverseLayout : Layout RecipeDigitReverseTM2.Alphabet Alphabet :=
  ⟨⟨reverseSlot,by intro a b h; cases a <;> cases b <;> simp_all [reverseSlot]⟩,fun k => by cases k <;> exact Equiv.refl (Fin 13)⟩

def machine : Phase → Stmt
  | .copy p => relocate copyLayout Phase.copy (fun _ => .width (.scan,1)) (SpanWordTransformTM2.machine p)
  | .width p => relocate widthLayout Phase.width (fun _ => .prefix (.ready false)) (CapWidthTM2.machine p)
  | .prefix p => relocate prefixLayout Phase.prefix (fun _ => .reverse .read) (RecipeTwoPrefixTM2.machine p)
  | .reverse p => relocate reverseLayout Phase.reverse (fun _ => .done) (RecipeDigitReverseTM2.machine p)
  | .done => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤14 := by
  cases p with
  | copy p => rw [machine,relocate_calls]; exact (SpanWordTransformTM2.stack_calls p).trans (by decide)
  | width p => rw [machine,relocate_calls]; exact (CapWidthTM2.stack_calls p).trans (by decide)
  | «prefix» p => rw [machine,relocate_calls]; exact (RecipeTwoPrefixTM2.stack_calls p).trans (by decide)
  | reverse p => rw [machine,relocate_calls]; exact RecipeDigitReverseTM2.stack_calls p
  | done => exact Nat.zero_le _

structure Values where
  template : List Bool := []
  copy : List Bool := []
  wide : List Bool := []
  widthCount : List Unit := []
  exp0 : List Unit := []
  exp1 : List Unit := []
  reverseDigits : List (Fin 13) := []
  forwardDigits : List (Fin 13) := []
  out : List TensorStreamGenerator.Symbol := []

def owned (s : Values) : Stacks
  | .template => s.template | .copy => s.copy | .wide => s.wide | .widthCount => s.widthCount
  | .exp0 => s.exp0 | .exp1 => s.exp1 | .reverseDigits => s.reverseDigits
  | .forwardDigits => s.forwardDigits | .out => s.out
  | _ => []

def input (t : List Bool) (e0 e1 : List Unit) (digits : List (Fin 13)) (v : Register) : Cfg :=
  ⟨some (.copy (.take (.mask true))),v,owned {template := t,exp0 := e0,exp1 := e1,reverseDigits := digits}⟩

def completed (w e : ℕ) (t : List Bool) (d : List (Fin 13)) : Values :=
  {template := t,wide := t++[false],widthCount := List.replicate (w+1) (),forwardDigits := d.reverse,
    out := TensorStreamGenerator.input w (List.replicate e Factor.two)}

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





theorem copy_round (s : Values) (v : Register) (he : s.copy=[]) :
    ∃ n≤7*s.template.length+4, ∃ r, Ticks (TM2.step machine) n
      ⟨some (.copy (.take (.mask true))),v,owned s⟩
      ⟨some (.width (.scan,1)),r,owned {s with copy := s.template}⟩ := by
  obtain ⟨k,hk,r,h⟩ := SpanWordTransformTM2.encoded_transform (.mask true) s.template v
  rw [SpanWordTransformMachine.word_mask_true] at h
  refine ⟨k,hk,r,?_⟩
  apply linked_exact copyLayout Phase.copy (fun _ => .width (.scan,1)) SpanWordTransformTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,copyLayout,copySlot,owned,SpanWordTransformTM2.bank,SpanWordTransformMachine.start,he] <;>
      (change List.map id _ = _; rw [List.map_id_fun]; rfl))
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .out rfl)

theorem width_round (s : Values) (v : Register) (he : s.wide=[]) (hc : s.widthCount=[]) :
    ∃ n≤5*s.copy.length+6, ∃ r, Ticks (TM2.step machine) n
      ⟨some (.width (.scan,1)),v,owned s⟩
      ⟨some (.prefix (.ready false)),r,
        owned {s with copy := [],wide := s.copy++[false],widthCount := List.replicate (s.copy.length+1) ()}⟩ := by
  obtain ⟨k,hk,r,h⟩ := CapWidthTM2.encoded_width 1 s.copy v
  refine ⟨k,by simpa using hk,r,?_⟩
  apply linked_exact widthLayout Phase.width (fun _ => .prefix (.ready false)) CapWidthTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,widthLayout,widthSlot,owned,CapWidthTM2.bank,CapWidthMachine.start,he,hc])
    all_goals first | (change List.map id _ = _; rw [List.map_id_fun]; rfl) |
      (constructor <;> first | rfl | (change List.map id _ = _; rw [List.map_id_fun]; rfl))
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .source rfl) | (exfalso; exact hj .output rfl) | (exfalso; exact hj .count rfl)

theorem prefix_round (s : Values) (v : Register) (w : ℕ) (ht : s.wide.length=w+1) :
    ∃ n≤RecipeTwoPrefixTM2.price w (s.exp0.length+s.exp1.length), ∃ r,
      Ticks (TM2.step machine) n ⟨some (.prefix (.ready false)),v,owned s⟩
        ⟨some (.reverse .read),r,
          owned {s with exp0 := [],exp1 := [],out := TensorStreamGenerator.input w (List.replicate (s.exp0.length+s.exp1.length) Factor.two)++s.out}⟩ := by
  obtain ⟨k,hk,r,h⟩ := RecipeTwoPrefixTM2.encoded_prefix s.exp0 s.exp1 s.wide ht s.out v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact prefixLayout Phase.prefix (fun _ => .reverse .read) RecipeTwoPrefixTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b with
    | exp0 | exp1 => change List.map id _ = _; rw [List.map_id_fun]; rfl
    | fixed b => cases b <;> (change List.map id _ = _; rw [List.map_id_fun]; rfl))
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .exp0 rfl) | (exfalso; exact hj .exp1 rfl) |
      (exfalso; exact hj (.fixed .out) rfl)

theorem reverse_round (s : Values) (v : Register) :
    ∃ n≤2*s.reverseDigits.length+2, ∃ r,
      Ticks (TM2.step machine) n ⟨some (.reverse .read),v,owned s⟩
        ⟨some .done,r,
          owned {s with reverseDigits := [],forwardDigits := s.reverseDigits.reverse++s.forwardDigits}⟩ := by
  obtain ⟨k,hk,r,h⟩ := RecipeDigitReverseTM2.encoded_reverse s.reverseDigits s.forwardDigits v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact reverseLayout Phase.reverse (fun _ => .done) RecipeDigitReverseTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      (change List.map id _ = _; rw [List.map_id_fun]; rfl))
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .input rfl) | (exfalso; exact hj .output rfl)

def price (w e l : ℕ) := 12*w+10+RecipeTwoPrefixTM2.price w e+2*l+3

theorem encoded_prelude {w : ℕ} (t : List Bool) (ht : t.length=w)
    (e0 e1 : List Unit) (d : List (Fin 13)) (v : Register) :
    ∃ n≤price w (e0.length+e1.length) d.length, ∃ r,
      Ticks (TM2.step machine) n (input t e0 e1 d v)
        ⟨none,r,owned (completed w (e0.length+e1.length) t d)⟩ := by
  let s₀ : Values := {template := t,exp0 := e0,exp1 := e1,reverseDigits := d}
  let s₁ : Values := {s₀ with copy := t}
  let s₂ : Values := {s₀ with wide := t++[false],widthCount := List.replicate (w+1) ()}
  let s₃ : Values := {s₂ with exp0 := [],exp1 := [],out := TensorStreamGenerator.input w (List.replicate (e0.length+e1.length) Factor.two)}
  let s₄ : Values := completed w (e0.length+e1.length) t d
  obtain ⟨i,hi,r₁,h₁⟩ := copy_round s₀ v rfl
  have h₁' : Ticks (TM2.step machine) i (input t e0 e1 d v) ⟨some (.width (.scan,1)),r₁,owned s₁⟩ := h₁
  obtain ⟨j,hj,r₂,h₂⟩ := width_round s₁ r₁ rfl rfl
  have h₂' : Ticks (TM2.step machine) j ⟨some (.width (.scan,1)),r₁,owned s₁⟩
      ⟨some (.prefix (.ready false)),r₂,owned s₂⟩ := by simpa only [s₀,s₁,s₂,ht] using h₂
  obtain ⟨k,hk,r₃,h₃⟩ := prefix_round s₂ r₂ w (by simp [s₂,ht])
  have h₃' : Ticks (TM2.step machine) k ⟨some (.prefix (.ready false)),r₂,owned s₂⟩
      ⟨some (.reverse .read),r₃,owned s₃⟩ := by simpa only [s₀,s₂,s₃,List.append_nil] using h₃
  obtain ⟨l,hl,r₄,h₄⟩ := reverse_round s₃ r₃
  have h₄' : Ticks (TM2.step machine) l ⟨some (.reverse .read),r₃,owned s₃⟩
      ⟨some .done,r₄,owned s₄⟩ := by simpa only [s₀,s₂,s₃,s₄,completed,List.append_nil] using h₄
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,r₄,owned s₄⟩ ⟨none,r₄,owned s₄⟩ := ticks_one rfl
  simp only [s₀,s₁,s₂,s₃,ht] at hi hj hk hl
  exact ⟨i+j+k+l+1,by unfold price; omega,r₄,
    ticks_join (ticks_join (ticks_join (ticks_join h₁' h₂') h₃') h₄') stop⟩

end Patience.Orders.Query.RecipeRecordPreludeTM2
