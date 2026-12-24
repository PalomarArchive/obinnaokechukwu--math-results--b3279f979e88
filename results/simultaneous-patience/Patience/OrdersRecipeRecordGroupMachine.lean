module
public import Patience.OrdersRecipeFixedRecordMachine
public import Patience.OrdersRecipePaleyRecordMachine

/-! # Exact physical source baseList and raisedList record groups
Produce the original two/two/Paley(j+1) or thirty-six/Paley(j)
source group. Each record is prepended in forward factor order, giving
precisely the right-to-left tensor-preparer convention. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeRecordGroupMachine

open Patience.Orders.Binary

abbrev Tape := List Unit
abbrev Word := List Bool
abbrev Payload := List TensorStreamGenerator.Symbol

inductive Config
  | first (raised : Bool) (j : Tape) (c : RecipeFixedRecordMachine.Config)
  | second (j : Tape) (c : RecipeFixedRecordMachine.Config)
  | paley (raised : Bool) (c : RecipePaleyRecordMachine.Config)
  | done (j : Tape) (t : Word) (out : Payload)

abbrev Control := (Bool × RecipeFixedRecordMachine.Control) ⊕
  (RecipeFixedRecordMachine.Control ⊕ ((Bool × RecipePaleyRecordMachine.Control) ⊕ Unit))

def control : Config → Control
  | .first b _ c => .inl (b,RecipeFixedRecordMachine.control c)
  | .second _ c => .inr (.inl (RecipeFixedRecordMachine.control c))
  | .paley b c => .inr (.inr (.inl (b,RecipePaleyRecordMachine.control c)))
  | .done _ _ _ => .inr (.inr (.inr ()))

def step : Config → Config
  | .first false j (.done t p) => .second j (RecipeFixedRecordMachine.start .two t p)
  | .first true j (.done t p) => .paley true (RecipePaleyRecordMachine.start j t p)
  | .first b j c => .first b j (RecipeFixedRecordMachine.step c)
  | .second j (.done t p) => .paley false (RecipePaleyRecordMachine.start (()::j) t p)
  | .second j c => .second j (RecipeFixedRecordMachine.step c)
  | .paley true (.done j t p) => .done j t p
  | .paley false (.done j t p) => .done j.tail t p
  | .paley b c => .paley b (RecipePaleyRecordMachine.step c)
  | q => q

def start (raised : Bool) (j : Tape) (t : Word) (p : Payload) : Config :=
  .first raised j (RecipeFixedRecordMachine.start (if raised then .thirtySix else .two) t p)

def result : Config → Option Payload
  | .done _ _ out => some out
  | _ => none

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def Within (n : ℕ) (c z : Config) : Prop := ∃ k≤n, run k c=z

theorem join {n k : ℕ} {c d e : Config} (h : Within n c d) (g : Within k d e) :
    Within (n+k) c e := by
  obtain ⟨i,hi,hc⟩ := h
  obtain ⟨j,hj,hd⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [run_add,hc,hd]⟩

theorem one {c d : Config} (h : step c=d) : Within 1 c d := ⟨1,le_rfl,h⟩

theorem lift {C : Type} (f : C → Config) (r : ℕ → C → C) (s : C → C) (stop : C → Prop)
    (zero : ∀ x, r 0 x=x) (succ : ∀ n x, r (n+1) x=r n (s x))
    (stable : ∀ x, stop x → s x=x)
    (drive : ∀ x, ¬stop x → step (f x)=f (s x))
    (n : ℕ) (a z : C) (e : r n a=z) : Within n (f a) (f z) := by
  have still (x : C) (h : stop x) : ∀ i, r i x=x := by
    intro i
    induction i with
    | zero => exact zero _
    | succ i ih => rwa [succ,stable _ h]
  induction n generalizing a with
  | zero =>
    rw [zero] at e
    subst z
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    classical
    by_cases h : stop a
    · rw [still _ h] at e
      subst z
      exact ⟨0,Nat.zero_le _,rfl⟩
    · rw [succ] at e
      obtain ⟨k,hk,he⟩ := ih (s a) e
      exact ⟨k+1,by omega,by simpa only [run,drive _ h] using he⟩

theorem fixed_lift (f : RecipeFixedRecordMachine.Config → Config)
    (h : ∀ q, (∀ t o, q≠.done t o) → step (f q)=f (RecipeFixedRecordMachine.step q))
    (k : ℕ) (q z : RecipeFixedRecordMachine.Config) (he : RecipeFixedRecordMachine.Within k q z) :
    Within k (f q) (f z) := by
  obtain ⟨i,hi,he⟩ := he
  obtain ⟨l,hl,eq⟩ := lift f RecipeFixedRecordMachine.run RecipeFixedRecordMachine.step
    (fun q => ∃ t o, q=.done t o) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro q ⟨t,o,rfl⟩; rfl) (fun q hq => h q (fun t o he => hq ⟨t,o,he⟩)) i q z he
  exact ⟨l,hl.trans hi,eq⟩

theorem first_lift (r : Bool) (j : Tape) (k : ℕ) (q z : RecipeFixedRecordMachine.Config)
    (h : RecipeFixedRecordMachine.Within k q z) : Within k (.first r j q) (.first r j z) := by
  refine fixed_lift (.first r j) ?_ k q z h
  intro q hq
  cases r <;> cases q <;> first | rfl | exact False.elim (hq _ _ rfl)

theorem second_lift (j : Tape) (k : ℕ) (q z : RecipeFixedRecordMachine.Config)
    (h : RecipeFixedRecordMachine.Within k q z) : Within k (.second j q) (.second j z) := by
  refine fixed_lift (.second j) ?_ k q z h
  intro q hq
  cases q <;> first | rfl | exact False.elim (hq _ _ rfl)

theorem paley_lift (r : Bool) (k : ℕ) (q z : RecipePaleyRecordMachine.Config)
    (h : RecipePaleyRecordMachine.Within k q z) : Within k (.paley r q) (.paley r z) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.paley r) RecipePaleyRecordMachine.run RecipePaleyRecordMachine.step
    (fun q => ∃ j t o, q=.done j t o) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro q ⟨j,t,o,rfl⟩; rfl)
    (by intro q hq; cases r <;> cases q <;> first | rfl | exact False.elim (hq ⟨_,_,_,rfl⟩)) i q z he
  exact ⟨l,hl.trans hi,eq⟩

theorem source_input_append (w : ℕ) (a b : List Factor) :
    TensorStreamGenerator.input w (a++b)=TensorStreamGenerator.input w b++TensorStreamGenerator.input w a := by
  induction a with
  | nil => simp only [List.nil_append,TensorStreamGenerator.input,List.append_nil]
  | cons x a ih => simp only [List.cons_append,TensorStreamGenerator.input,ih,List.append_assoc]

def basePrice (s j : ℕ) := 2*RecipeFixedRecordMachine.price s+RecipePaleyRecordMachine.price s (j+1)+3

def raisedPrice (s j : ℕ) := RecipeFixedRecordMachine.price s+RecipePaleyRecordMachine.price s j+2

theorem physical_base_group {w j : ℕ} (t : Word) (ht : t.length=w+1) (tail : Payload)
    (h : size (.paley (j+1))<2^(w+1)) :
    Within (basePrice (w+1) j) (start false (List.replicate j ()) t tail)
      (.done (List.replicate j ()) t (TensorStreamGenerator.input w (baseList j)++tail)) := by
  let s := w+1
  let u := List.replicate j ()
  let a := TensorStreamGenerator.inputRecord w .two++tail
  let b := TensorStreamGenerator.inputRecord w .two++a
  let p := TensorStreamGenerator.inputRecord w (.paley (j+1))++b
  have h0 := first_lift false u _ _ _ (RecipeFixedRecordMachine.physical_fixed_record .two t ht tail)
  have e0 : step (.first false u (.done t a))=.second u (RecipeFixedRecordMachine.start .two t a) := rfl
  have h1 := second_lift u _ _ _ (RecipeFixedRecordMachine.physical_fixed_record .two t ht a)
  have e1 : step (.second u (.done t b))=.paley false (RecipePaleyRecordMachine.start (()::u) t b) := rfl
  have h2 := paley_lift false _ _ _ (RecipePaleyRecordMachine.physical_paley_record t ht b h)
  have e2 : step (.paley false (.done (()::u) t p))=.done u t p := rfl
  have H := join (join (join (join (join h0 (one e0)) h1) (one e1)) h2) (one e2)
  have hp : RecipeFixedRecordMachine.price s+1+RecipeFixedRecordMachine.price s+1+
    RecipePaleyRecordMachine.price s (j+1)+1=basePrice s j := by unfold basePrice; omega
  rw [hp] at H
  simpa only [start,Bool.false_eq_true,ite_false,u,p,b,a,baseList,TensorStreamGenerator.input,
    List.nil_append,List.append_assoc] using H

theorem physical_raised_group {w j : ℕ} (t : Word) (ht : t.length=w+1) (tail : Payload)
    (h : size (.paley j)<2^(w+1)) :
    Within (raisedPrice (w+1) j) (start true (List.replicate j ()) t tail)
      (.done (List.replicate j ()) t (TensorStreamGenerator.input w (raisedList j)++tail)) := by
  let s := w+1
  let u := List.replicate j ()
  let a := TensorStreamGenerator.inputRecord w .thirtySix++tail
  let p := TensorStreamGenerator.inputRecord w (.paley j)++a
  have h0 := first_lift true u _ _ _ (RecipeFixedRecordMachine.physical_fixed_record .thirtySix t ht tail)
  have e0 : step (.first true u (.done t a))=.paley true (RecipePaleyRecordMachine.start u t a) := rfl
  have h1 := paley_lift true _ _ _ (RecipePaleyRecordMachine.physical_paley_record t ht a h)
  have e1 : step (.paley true (.done u t p))=.done u t p := rfl
  have H := join (join (join h0 (one e0)) h1) (one e1)
  have hp : RecipeFixedRecordMachine.price s+1+RecipePaleyRecordMachine.price s j+1=raisedPrice s j := by
    unfold raisedPrice; omega
  rw [hp] at H
  simpa only [start,ite_true,u,p,a,raisedList,TensorStreamGenerator.input,List.nil_append,List.append_assoc] using H

end Patience.Orders.Query.RecipeRecordGroupMachine
