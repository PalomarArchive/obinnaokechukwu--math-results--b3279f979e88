module
public import Patience.OrdersRecipePaleyPrepareTM2
public import Patience.OrdersRecipeFactorRecordWriterTM2

/-! # Actual standard Paley record emission and reusable frame
The size and degree are consumed by the standard writer, then the three
residual arithmetic words and original unary round tokens are drained in
charged steps; level, template and stream are the only surviving owners. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePaleyRecordTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev P := RecipePaleyPrepareTM2.Bank
abbrev Bank := P ⊕ Unit
abbrev Alphabet : Bank → Type
  | .inl k => RecipePaleyPrepareTM2.Alphabet k
  | .inr _ => TensorStreamGenerator.Symbol
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Register := Option Bool
abbrev Payload := List TensorStreamGenerator.Symbol
open RecipePaleyPrepareTM2 (levelBank roundsBank degreeBank templateBank threeBank oneBank sizeBank powerKey)
abbrev level : Bank := .inl levelBank
abbrev template : Bank := .inl templateBank
abbrev out : Bank := .inr ()
inductive Phase
  | prepare (p : RecipePaleyPrepareTM2.Phase)
  | write (a : Bool) (p : RecipeFactorRecordWriterTM2.Phase)
  | drain (a : Bool) (i : Fin 5)
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def prepLayout : Layout RecipePaleyPrepareTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩
def writeSlot : RecipeFactorRecordWriterTM2.Bank → Bank
  | .size => .inl sizeBank
  | .degree => .inl degreeBank
  | .out => out
def writeLayout : Layout RecipeFactorRecordWriterTM2.Alphabet Alphabet :=
  ⟨⟨writeSlot,by decide⟩,fun k => match k with
      | .size => Equiv.refl Bool
      | .degree => Equiv.refl Unit
      | .out => Equiv.refl TensorStreamGenerator.Symbol⟩
def drainKey (a : Bool) : ℕ → Bank
  | 0 => .inl threeBank
  | 1 => .inl (.inl (powerKey a))
  | 2 => .inl oneBank
  | _ => .inl roundsBank

def drainPC (a : Bool) (i : ℕ) : Phase := .drain a ⟨i%5,Nat.mod_lt _ (by decide)⟩

def machine : Phase → Stmt
  | .prepare p => relocate prepLayout Phase.prepare (fun r => .write (r.getD false) (.tag .paley))
      (RecipePaleyPrepareTM2.machine p)
  | .write a p => relocate writeLayout (Phase.write a) (fun _ => .drain a 0)
      (RecipeFactorRecordWriterTM2.machine p)
  | .drain a i => if h : i.val<4 then
      StackBankDrain.loop (drainKey a i.val) (.drain a i) (.drain a ⟨i.val+1,by omega⟩)
    else .halt

def owned (j : List Unit) (t : List Bool) (tail : Payload) : Stacks
  | .inl k => (RecipePaleyPrepareTM2.initial j t none).stk k
  | .inr _ => tail
def initial (j : List Unit) (t : List Bool) (tail : Payload) (v : Register) : Cfg :=
  ⟨some (.prepare (.pref (.seed false))),v,owned j t tail⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | prepare p => rw [machine,relocate_calls];exact RecipePaleyPrepareTM2.stack_calls p
  | write a p => rw [machine,relocate_calls];exact RecipeFactorRecordWriterTM2.stack_calls p
  | drain a i =>
    simp only [machine]
    split
    · exact le_rfl
    · exact Nat.zero_le _

private theorem prepView (s : Stacks) (k : P) : project prepLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl
private def writerBank (s : Stacks) : ∀ k : RecipeFactorRecordWriterTM2.Bank, List (RecipeFactorRecordWriterTM2.Alphabet k)
  | .size => s (.inl sizeBank)
  | .degree => s (.inl degreeBank)
  | .out => s out
private theorem writeView (s : Stacks) (k : RecipeFactorRecordWriterTM2.Bank) :
    project writeLayout s k=writerBank s k := by
  cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

def price (j w : ℕ) := RecipePaleyPrepareTM2.price j (w+1)+
    (2*(w+1+(2*j+1))+6)+4*(w+2)+1

theorem encoded_paley {j w : ℕ} (t : List Bool) (ht : t.length=w+1)
    (tail : Payload) (hf : size (.paley j)<2^(w+1)) (v : Register) :
    ∃ k≤price j w, ∃ r,
      Ticks (TM2.step machine) k (initial (List.replicate j ()) t tail v)
        ⟨none,r,owned (List.replicate j ()) t (TensorStreamGenerator.inputRecord w (.paley j)++tail)⟩ := by
  let u := List.replicate j ()
  let d := List.replicate (2*j+1) ()
  let b := bits (w+1) 3
  let p := bits (w+1) (3^(2*j+1))
  let one := bits (w+1) 1
  let sz := bits (w+1) (size (.paley j))
  let payload := TensorStreamGenerator.inputRecord w (.paley j)++tail
  obtain ⟨i,hi,a,hI⟩ := RecipePaleyPrepareTM2.encoded_prepare t ht hf v
  have h0 : Related prepLayout Phase.prepare (fun r => .write (r.getD false) (.tag .paley))
      (RecipePaleyPrepareTM2.initial u t v) (initial u t tail v) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [prepView];rfl
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next prepLayout Phase.prepare
    (fun r => .write (r.getD false) (.tag .paley)) RecipePaleyPrepareTM2.machine machine (fun _ => rfl) hI h0
  let before := RecipePaleyPrepareTM2.finished u d t b p one sz a
  have hs (k : P) : s (.inl k)=before k := by
    have e := congrFun hP k
    rw [prepView] at e
    exact e
  have htail : s out=tail := hF _ (by intro k eq; cases eq)
  obtain ⟨k,hk,r,hK⟩ := RecipeFactorRecordWriterTM2.encoded_inputRecord w (.paley j) tail (some a)
  have h1 : Related writeLayout (Phase.write a) (fun _ => .drain a 0)
      (RecipeFactorRecordWriterTM2.active (RecipeFactorRecordWriter.start sz d .paley tail) (some a))
      (⟨some (.write a (.tag .paley)),some a,s⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [writeView]
    cases k with
    | out => exact htail
    | size => exact hs sizeBank
    | degree =>
      change s (.inl degreeBank)=d
      exact (hs degreeBank).trans (Function.update_self _ _ _)
  obtain ⟨f,hT,hQ,hG⟩ := halt_to_next writeLayout (Phase.write a) (fun _ => .drain a 0)
    RecipeFactorRecordWriterTM2.machine machine (fun _ => rfl) hK h1
  have hh (k : RecipeFactorRecordWriterTM2.Bank) : writerBank f k=
      (RecipeFactorRecordWriterTM2.halted ⟨.done,[],[],payload⟩ r).stk k := by
    have e := congrFun hQ k
    rw [writeView] at e
    exact e
  have hkeep (k : P) (h₁ : k≠sizeBank) (h₂ : k≠degreeBank) : f (.inl k)=before k := by
    have e := hG (.inl k) (by
      intro z e
      cases z with
      | size => exact h₁ (Sum.inl_injective e)
      | degree => exact h₂ (Sum.inl_injective e)
      | out => cases e)
    exact e.trans (hs k)
  have hd (i : ℕ) (_hi : 0 ≤ i) (hj : i < 0 + 4) :
      machine (drainPC a i)=StackBankDrain.loop (drainKey a i) (drainPC a i) (drainPC a (i+1)) := by
    have hi' : i<5 := by omega
    have hj' : i+1<5 := by omega
    simp only [drainPC,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj',machine]
    split
    · rfl
    · omega
  have hlimit (z : ℕ) (_hz : 0 ≤ z) (hz : z < 0 + 4) : (f (drainKey a z)).length≤w+1 := by
    have hz' : z=0∨z=1∨z=2∨z=3 := by omega
    rcases hz' with rfl|rfl|rfl|rfl
    · rw [show drainKey a 0=.inl threeBank from rfl,hkeep _ (by decide) (by decide)]
      change b.length≤w+1
      exact le_of_eq (bits_length ..)
    · cases a <;> rw [show drainKey _ 1=.inl (.inl (powerKey _)) from rfl,
        hkeep _ (by decide) (by decide)] <;> change p.length≤w+1 <;> exact le_of_eq (bits_length ..)
    · rw [show drainKey a 2=.inl oneBank from rfl,hkeep _ (by decide) (by decide)]
      change one.length≤w+1
      exact le_of_eq (bits_length ..)
    · rw [show drainKey a 3=.inl roundsBank from rfl,hkeep _ (by decide) (by decide)]
      have hw : 2≤w+1 := by
        by_contra hn
        have h0 : w=0 := by omega
        subst w
        have hp : 3≤3^(2*j+1) := by
          simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<3) (show 1≤2*j+1 by omega)
        change 3^(2*j+1)+1<2 at hf
        omega
      exact hw
  obtain ⟨l,hl,z,g,hD,hEmpty,hRest⟩ := StackIndexedDrain.scan machine (drainKey a) (drainPC a) 0 4 (w+1) hd f r hlimit
  have hFinal : g=owned u t payload := by
    funext key
    by_cases hDrain : ∃ i : ℕ, 0 ≤ i ∧ i < 0 + 4 ∧ drainKey a i=key
    · rw [hEmpty key hDrain]
      obtain ⟨i,_,hi,rfl⟩ := hDrain
      have ht : i=0∨i=1∨i=2∨i=3 := by omega
      rcases ht with rfl|rfl|rfl|rfl <;> cases a <;> rfl
    · rw [hRest key (fun i hi hj he => hDrain ⟨i,hi,hj,he⟩)]
      rcases key with k | k
      · by_cases hsz : k=sizeBank
        · subst k
          exact hh .size
        · by_cases hdeg : k=degreeBank
          · subst k
            exact hh .degree
          · rw [hkeep k hsz hdeg]
            have h3 : k≠threeBank := fun e => hDrain ⟨0,by omega,by omega,congrArg Sum.inl e.symm⟩
            have hpow : k≠.inl (powerKey a) := fun e => hDrain ⟨1,by omega,by omega,congrArg Sum.inl e.symm⟩
            have hone : k≠oneBank := fun e => hDrain ⟨2,by omega,by omega,congrArg Sum.inl e.symm⟩
            have hround : k≠roundsBank := fun e => hDrain ⟨3,by omega,by omega,congrArg Sum.inl e.symm⟩
            rcases k with (k|k)
            · rcases k with (k|k)
              · cases k <;> first | contradiction | rfl
              · rcases k with (k|k)
                · cases k <;> first | contradiction | rfl
                · rcases k with (k|k)
                  · cases k <;> cases a <;> first | contradiction | rfl
                  · rfl
            · cases k <;> first | contradiction | rfl
      · cases k
        exact hh .out
  rw [hFinal] at hD
  have stop : Ticks (TM2.step machine) 1 ⟨some (.drain a 4),z,owned u t payload⟩
      ⟨none,z,owned u t payload⟩ := ticks_one rfl
  refine ⟨i+k+l+1,?_,z,ticks_join (ticks_join (ticks_join hS hT) hD) stop⟩
  unfold price
  simp only [FactorDispatchMachine.degree,List.length_replicate] at hk
  omega

end Patience.Orders.Query.RecipePaleyRecordTM2
