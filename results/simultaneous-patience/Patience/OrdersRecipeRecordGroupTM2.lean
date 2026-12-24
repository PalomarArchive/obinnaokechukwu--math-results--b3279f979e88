module
public import Patience.OrdersRecipePaleyRecordTM2
public import Patience.OrdersRecipeFixedRecordTM2

/-! # Actual standard base and raised record groups
The template, current level, and payload have one physical owner each.
The base path emits two fixed twos and increments/restores the actual
unary level for Paley(j+1); the raised path emits 36 and Paley(j).
All child scratch is empty when the group returns. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeRecordGroupTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev P := RecipePaleyRecordTM2.Bank
abbrev F := RecipeFixedRecordTM2.Bank
abbrev Bank := P ⊕ F
instance : DecidableEq Bank := by
  let _ : DecidableEq P := inferInstanceAs (DecidableEq RecipePaleyRecordTM2.Bank)
  exact inferInstanceAs (DecidableEq (P ⊕ F))
abbrev Alphabet : Bank → Type
  | .inl k => RecipePaleyRecordTM2.Alphabet k
  | .inr k => RecipeFixedRecordTM2.Alphabet k
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Register := Option Bool
abbrev Payload := List TensorStreamGenerator.Symbol
abbrev level : Bank := .inl RecipePaleyRecordTM2.level
abbrev template : Bank := .inl RecipePaleyRecordTM2.template
abbrev out : Bank := .inl RecipePaleyRecordTM2.out
inductive Phase
  | fixed (s : Fin 3) (p : RecipeFixedRecordTM2.Phase)
  | increase
  | paley (raised : Bool) (p : RecipePaleyRecordTM2.Phase)
  | finish (raised : Bool)
  | done
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def fixedSlot : F → Bank
  | .template => template
  | .out => out
  | k => .inr k
def fixedLayout : Layout RecipeFixedRecordTM2.Alphabet Alphabet :=
  ⟨⟨fixedSlot,by intro x y h;cases x <;> cases y <;> simp_all [fixedSlot]⟩,fun k => by cases k <;>
      first | exact Equiv.refl Bool | exact Equiv.refl Unit | exact Equiv.refl TensorStreamGenerator.Symbol⟩
def paleyLayout : Layout RecipePaleyRecordTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩
def nextFixed (s : Fin 3) : Phase :=
  if s=0 then .fixed 1 (RecipeFixedRecordTM2.startPhase .two)
  else if s=1 then .increase
  else .paley true (.prepare (.pref (.seed false)))

def machine : Phase → Stmt
  | .fixed s p => relocate fixedLayout (Phase.fixed s) (fun _ => nextFixed s) (RecipeFixedRecordTM2.machine p)
  | .increase => .push level (fun _ => ()) (.goto (fun _ => .paley false (.prepare (.pref (.seed false)))))
  | .paley b p => relocate paleyLayout (Phase.paley b) (fun _ => .finish b) (RecipePaleyRecordTM2.machine p)
  | .finish false => .pop level (fun v _ => v) (.goto (fun _ => .done))
  | .finish true => .goto (fun _ => .done)
  | .done => .halt

def owned (j : List Unit) (t : List Bool) (tail : Payload) : Stacks
  | .inl k => RecipePaleyRecordTM2.owned j t tail k
  | .inr _ => []
def startPhase (b : Bool) : Phase :=
  if b then .fixed 2 (RecipeFixedRecordTM2.startPhase .thirtySix)
  else .fixed 0 (RecipeFixedRecordTM2.startPhase .two)
def initial (b : Bool) (j : List Unit) (t : List Bool) (tail : Payload) (v : Register) : Cfg :=
  ⟨some (startPhase b),v,owned j t tail⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | fixed s p => rw [machine,relocate_calls];exact RecipeFixedRecordTM2.stack_calls p
  | paley b p => rw [machine,relocate_calls];exact RecipePaleyRecordTM2.stack_calls p
  | finish b => cases b <;> first | exact le_rfl | exact Nat.zero_le _
  | increase => exact le_rfl
  | done => exact Nat.zero_le _

private theorem linked_exact {B L : Type} [DecidableEq B] {Γ : B → Type}
    (e : Layout Γ Alphabet) (tag : L → Phase) (finish : Register → Phase)
    (child : L → TM2.Stmt Γ L Register)
    (hCode : ∀ pc, machine (tag pc)=relocate e tag finish (child pc))
    {p : L} {v v' : Register} {s s' : Stacks} {n : ℕ}
    (h : Ticks (TM2.step child) n ⟨some p,v,project e s⟩ ⟨none,v',project e s'⟩)
    (hf : ∀ j, (∀ k, j≠e.slot k) → s' j=s j) :
    Ticks (TM2.step machine) n ⟨some (tag p),v,s⟩ ⟨some (finish v'),v',s'⟩ := by
  obtain ⟨t,ht,hProj,hFrame⟩ := halt_to_next e tag finish child machine hCode h
    (b := ⟨some (tag p),v,s⟩) ⟨rfl,rfl,rfl⟩
  have hS : t=s' := by
    funext j
    by_cases hmem : ∃ k, j=e.slot k
    · obtain ⟨k,rfl⟩ := hmem
      have hh := congrFun hProj k
      exact (List.map_injective_iff.mpr (e.symbols k).symm.injective) hh
    · have hne : ∀ k, j≠e.slot k := fun k hk => hmem ⟨k,hk⟩
      exact (hFrame _ hne).trans (hf _ hne).symm
  simpa only [hS] using ht

private theorem fixed_project (j : List Unit) (t : List Bool) (tail : Payload) :
    project fixedLayout (owned j t tail)=RecipeFixedRecordTM2.owned ⟨t,[],tail⟩ := by
  funext k
  cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
private theorem paley_project (j : List Unit) (t : List Bool) (tail : Payload) :
    project paleyLayout (owned j t tail)=RecipePaleyRecordTM2.owned j t tail := by
  funext k
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem payload_frame (j : List Unit) (t : List Bool) (p q : Payload) (k : Bank) (h : k≠out) :
    owned j t p k=owned j t q k := by
  rcases k with (k|k)
  · cases k with
    | inl k => rfl
    | inr k => cases k;exact False.elim (h rfl)
  · rfl

theorem fixedRound (s : Fin 3) (tag : FixedFactorMachine.Tag) (j : List Unit)
    {w : ℕ} (t : List Bool) (ht : t.length=w+1) (tail : Payload) (v : Register) :
    ∃ n≤9*(w+1)+12,∃ r,Ticks (TM2.step machine) n
      ⟨some (.fixed s (RecipeFixedRecordTM2.startPhase tag)),v,owned j t tail⟩
      ⟨some (nextFixed s),r,owned j t (TensorStreamGenerator.inputRecord w
        (RecipeFixedRecordMachine.sourceFactor tag)++tail)⟩ := by
  obtain ⟨k,hk,r,h⟩ := RecipeFixedRecordTM2.encoded_fixed_record tag t ht tail v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact fixedLayout (Phase.fixed s) (fun _ => nextFixed s) RecipeFixedRecordTM2.machine (fun _ => rfl)
  · rw [fixed_project,fixed_project]
    exact h
  · intro j hj
    apply payload_frame
    exact hj .out

theorem paleyRound (b : Bool) {j w : ℕ} (t : List Bool) (ht : t.length=w+1)
    (tail : Payload) (hfit : size (.paley j)<2^(w+1)) (v : Register) :
    ∃ n≤RecipePaleyRecordTM2.price j w,∃ r,Ticks (TM2.step machine) n
      ⟨some (.paley b (.prepare (.pref (.seed false)))),v,owned (List.replicate j ()) t tail⟩
      ⟨some (.finish b),r,owned (List.replicate j ()) t (TensorStreamGenerator.inputRecord w (.paley j)++tail)⟩ := by
  obtain ⟨k,hk,r,h⟩ := RecipePaleyRecordTM2.encoded_paley t ht tail hfit v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact paleyLayout (Phase.paley b) (fun _ => .finish b) RecipePaleyRecordTM2.machine (fun _ => rfl)
  · rw [paley_project,paley_project]
    exact h
  · intro j hj
    apply payload_frame
    exact hj RecipePaleyRecordTM2.out

def basePrice (w j : ℕ) := 2*(9*(w+1)+12)+RecipePaleyRecordTM2.price (j+1) w+3
def raisedPrice (w j : ℕ) := 9*(w+1)+12+RecipePaleyRecordTM2.price j w+2

theorem encoded_base {j w : ℕ} (t : List Bool) (ht : t.length=w+1)
    (tail : Payload) (hfit : size (.paley (j+1))<2^(w+1)) (v : Register) :
    ∃ n≤basePrice w j,∃ r,Ticks (TM2.step machine) n
      (initial false (List.replicate j ()) t tail v)
      ⟨none,r,owned (List.replicate j ()) t (TensorStreamGenerator.input w (baseList j)++tail)⟩ := by
  let u := List.replicate j ()
  let p₁ := TensorStreamGenerator.inputRecord w .two++tail
  let p₂ := TensorStreamGenerator.inputRecord w .two++p₁
  let p₃ := TensorStreamGenerator.inputRecord w (.paley (j+1))++p₂
  obtain ⟨k,hk,r,hK⟩ := fixedRound 0 .two u t ht tail v
  obtain ⟨l,hl,s,hL⟩ := fixedRound 1 .two u t ht p₁ r
  have e₁ : Ticks (TM2.step machine) 1 ⟨some .increase,s,owned u t p₂⟩
      ⟨some (.paley false (.prepare (.pref (.seed false)))),s,owned (()::u) t p₂⟩ := by
    apply ticks_one
    simp only [TM2.step,machine,TM2.stepAux]
    congr 1; congr 1
    funext k
    rcases k with ((k|k)|k)
    · rcases k with (k|k)
      · rcases k with (k|k)
        · cases k <;> rfl
        · rcases k with (k|k)
          · cases k <;> rfl
          · rfl
      · rfl
    · rfl
    · rfl
  obtain ⟨z,hz,r',hZ⟩ := paleyRound false t ht p₂ hfit s
  have e₂ : Ticks (TM2.step machine) 1 ⟨some (.finish false),r',owned (()::u) t p₃⟩
      ⟨some .done,r',owned u t p₃⟩ := by
    apply ticks_one
    simp only [TM2.step,machine,TM2.stepAux]
    congr 1; congr 1
    funext k
    rcases k with ((k|k)|k)
    · rcases k with (k|k)
      · rcases k with (k|k)
        · cases k <;> rfl
        · rcases k with (k|k)
          · cases k <;> rfl
          · rfl
      · rfl
    · rfl
    · rfl
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,r',owned u t p₃⟩ ⟨none,r',owned u t p₃⟩ := ticks_one rfl
  have h := ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hK hL) e₁) hZ) e₂) stop
  refine ⟨k+l+1+z+1+1,by unfold basePrice;omega,r',?_⟩
  simpa only [initial,startPhase,Bool.false_eq_true,ite_false,u,p₃,p₂,p₁,baseList,TensorStreamGenerator.input,List.nil_append,List.append_assoc] using h

theorem encoded_raised {j w : ℕ} (t : List Bool) (ht : t.length=w+1)
    (tail : Payload) (hfit : size (.paley j)<2^(w+1)) (v : Register) :
    ∃ n≤raisedPrice w j,∃ r,Ticks (TM2.step machine) n
      (initial true (List.replicate j ()) t tail v)
      ⟨none,r,owned (List.replicate j ()) t (TensorStreamGenerator.input w (raisedList j)++tail)⟩ := by
  let u := List.replicate j ()
  let p₁ := TensorStreamGenerator.inputRecord w .thirtySix++tail
  let p₂ := TensorStreamGenerator.inputRecord w (.paley j)++p₁
  obtain ⟨k,hk,r,hK⟩ := fixedRound 2 .thirtySix u t ht tail v
  obtain ⟨z,hz,r',hZ⟩ := paleyRound true t ht p₁ hfit r
  have e : Ticks (TM2.step machine) 2 ⟨some (.finish true),r',owned u t p₂⟩
      ⟨none,r',owned u t p₂⟩ := .cons rfl (ticks_one rfl)
  have h := ticks_join (ticks_join hK hZ) e
  refine ⟨k+z+2,by unfold raisedPrice;omega,r',?_⟩
  simpa only [initial,startPhase,ite_true,u,p₂,p₁,raisedList,TensorStreamGenerator.input,List.nil_append,List.append_assoc] using h
theorem advance_level (u : List Unit) (t : List Bool) (p : Payload) :
    update (owned u t p) level (()::u)=owned (()::u) t p := by
  funext k
  rcases k with ((k|k)|k)
  · rcases k with (k|k)
    · rcases k with (k|k)
      · cases k <;> rfl
      · rcases k with (k|k)
        · cases k <;> rfl
        · rfl
    · rfl
  · rfl
  · rfl
end Patience.Orders.Query.RecipeRecordGroupTM2
