module
public import Patience.OrdersRecipeRecordGroupMachine

/-! # Physically emit source exchangeList records
Process each base/raised group in the actual source order by the
finite repetition counter. Each group produces its real arithmetic
record symbols onto the physical input stack for TensorStreamGenerator. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeRecordRepeatMachine

abbrev Tape := List Unit
abbrev Word := List Bool
abbrev Payload := List TensorStreamGenerator.Symbol

def sourceGroup (b : Bool) (j : ℕ) : List Factor := if b then raisedList j else baseList j

def groupPrice (b : Bool) (s j : ℕ) :=
  if b then RecipeRecordGroupMachine.raisedPrice s j else RecipeRecordGroupMachine.basePrice s j

inductive Config
  | ready (r : Bool) (n : Fin 13) (j : Tape) (t : Word) (tail : Payload)
  | group (r : Bool) (n : Fin 13) (c : RecipeRecordGroupMachine.Config)
  | done (j : Tape) (t : Word) (out : Payload)

abbrev Control := (Bool × Fin 13) ⊕ ((Bool × Fin 13 × RecipeRecordGroupMachine.Control) ⊕ Unit)

def control : Config → Control
  | .ready r n _ _ _ => .inl (r,n)
  | .group r n c => .inr (.inl (r,n,RecipeRecordGroupMachine.control c))
  | .done _ _ _ => .inr (.inr ())

def step : Config → Config
  | .ready r n j t tail =>
    if h : n.val=0 then .done j t tail
    else .group r ⟨n.val-1,by omega⟩ (RecipeRecordGroupMachine.start r j t tail)
  | .group r n (.done j t tail) => .ready r n j t tail
  | .group r n c => .group r n (RecipeRecordGroupMachine.step c)
  | .done j t out => .done j t out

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

theorem group_lift (r : Bool) (n : Fin 13) (k : ℕ) (q z : RecipeRecordGroupMachine.Config)
    (h : RecipeRecordGroupMachine.Within k q z) : Within k (.group r n q) (.group r n z) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.group r n) RecipeRecordGroupMachine.run RecipeRecordGroupMachine.step
    (fun c => ∃ j t o, c=.done j t o) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨j,t,o,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)) i q z he
  exact ⟨l,hl.trans hi,eq⟩

def price (b : Bool) (s j n : ℕ) := n*(groupPrice b s j+2)+1

theorem physical_repeat (b : Bool) {w j : ℕ} (t : Word) (ht : t.length=w+1) (tail : Payload)
    (hb : size (.paley (j+1))<2^(w+1)) (hr : size (.paley j)<2^(w+1)) (n : ℕ) (hn : n≤12) :
    Within (price b (w+1) j n) (.ready b ⟨n,by omega⟩ (List.replicate j ()) t tail)
      (.done (List.replicate j ()) t (TensorStreamGenerator.input w (copiesOf n (sourceGroup b j))++tail)) := by
  let s := w+1
  let u := List.replicate j ()
  let f := sourceGroup b j
  let z := TensorStreamGenerator.input w f
  induction n generalizing tail with
  | zero =>
    simpa only [price,Nat.zero_mul,Nat.zero_add,copiesOf,List.replicate_zero,List.flatten_nil,
      TensorStreamGenerator.input,List.nil_append] using
      (show Within 1 (.ready b ⟨0,by decide⟩ (List.replicate j ()) t tail) (.done (List.replicate j ()) t tail) from one rfl)
  | succ n ih =>
    let m : Fin 13 := ⟨n,by omega⟩
    have e0 : step (.ready b ⟨n+1,by omega⟩ u t tail)=.group b m (RecipeRecordGroupMachine.start b u t tail) := rfl
    have hg : RecipeRecordGroupMachine.Within (groupPrice b s j) (RecipeRecordGroupMachine.start b u t tail)
        (.done u t (z++tail)) := by
      cases b
      · exact RecipeRecordGroupMachine.physical_base_group t ht tail hb
      · exact RecipeRecordGroupMachine.physical_raised_group t ht tail hr
    have h0 := group_lift b m _ _ _ hg
    have e1 : step (.group b m (.done u t (z++tail)))=.ready b m u t (z++tail) := rfl
    have h1 := ih (z++tail) (by omega)
    have H := join (join (join (one e0) h0) (one e1)) h1
    have hp : 1+groupPrice b s j+1+price b s j n=price b s j (n+1) := by
      unfold price
      rw [Nat.succ_mul n (groupPrice b s j+2)]
      omega
    have hl : copiesOf (n+1) f=f++copiesOf n f := by
      simp only [copiesOf,List.replicate_succ,List.flatten_cons]
    rw [hp] at H
    simpa only [s,u,f,z,hl,RecipeRecordGroupMachine.source_input_append,List.append_assoc] using H

end Patience.Orders.Query.RecipeRecordRepeatMachine

namespace Patience.Orders.Query.RecipeExchangeRecordMachine

abbrev Tape := List Unit
abbrev Word := List Bool
abbrev Payload := List TensorStreamGenerator.Symbol

inductive Config
  | base (m : Fin 13) (c : RecipeRecordRepeatMachine.Config)
  | raised (c : RecipeRecordRepeatMachine.Config)


abbrev Control := (Fin 13 × RecipeRecordRepeatMachine.Control) ⊕ RecipeRecordRepeatMachine.Control

def control : Config → Control
  | .base m c => .inl (m,RecipeRecordRepeatMachine.control c)
  | .raised c => .inr (RecipeRecordRepeatMachine.control c)

def step : Config → Config
  | .base m (.done j t tail) => .raised (.ready true m j t tail)
  | .base m c => .base m (RecipeRecordRepeatMachine.step c)
  | .raised c => .raised (RecipeRecordRepeatMachine.step c)

def start (m : Fin 13) (j : Tape) (t : Word) (tail : Payload) : Config :=
  .base m (.ready false ⟨12-m.val,by omega⟩ j t tail)

def result : Config → Option Payload
  | .raised (.done _ _ out) => some out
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

theorem base_lift (m : Fin 13) (k : ℕ) (q z : RecipeRecordRepeatMachine.Config)
    (h : RecipeRecordRepeatMachine.Within k q z) : Within k (.base m q) (.base m z) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.base m) RecipeRecordRepeatMachine.run RecipeRecordRepeatMachine.step
    (fun c => ∃ j t o, c=.done j t o) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨j,t,o,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)) i q z he
  exact ⟨l,hl.trans hi,eq⟩

theorem raised_run (k : ℕ) (q : RecipeRecordRepeatMachine.Config) :
    run k (.raised q)=.raised (RecipeRecordRepeatMachine.run k q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => exact ih _

def price (s j : ℕ) (m : Fin 13) := RecipeRecordRepeatMachine.price false s j (12-m.val)+
  RecipeRecordRepeatMachine.price true s j m.val+1

theorem physical_exchange_records {w j : ℕ} (m : Fin 13) (t : Word) (ht : t.length=w+1)
    (tail : Payload) (hb : size (.paley (j+1))<2^(w+1)) (hr : size (.paley j)<2^(w+1)) :
    Within (price (w+1) j m) (start m (List.replicate j ()) t tail)
      (.raised (.done (List.replicate j ()) t (TensorStreamGenerator.input w (exchangeList j m.val)++tail))) := by
  let u := List.replicate j ()
  let p := TensorStreamGenerator.input w (copiesOf (12-m.val) (baseList j))++tail
  let out := TensorStreamGenerator.input w (copiesOf m.val (raisedList j))++p
  have h0 := base_lift m _ _ _ (RecipeRecordRepeatMachine.physical_repeat false t ht tail hb hr (12-m.val) (by omega))
  have e0 : step (.base m (.done u t p))=.raised (.ready true m u t p) := rfl
  obtain ⟨k,hk,he⟩ := RecipeRecordRepeatMachine.physical_repeat true t ht p hb hr m.val (by omega)
  have h1 : Within (RecipeRecordRepeatMachine.price true (w+1) j m.val) (.raised (.ready true m u t p))
      (.raised (.done u t out)) := ⟨k,hk,by rw [raised_run]; exact congrArg Config.raised he⟩
  have H := join (join h0 (one e0)) h1
  have hp : RecipeRecordRepeatMachine.price false (w+1) j (12-m.val)+1+
      RecipeRecordRepeatMachine.price true (w+1) j m.val=price (w+1) j m := by unfold price; omega
  rw [hp] at H
  simpa only [p,out,u,start,exchangeList,RecipeRecordGroupMachine.source_input_append,List.append_assoc,
    RecipeRecordRepeatMachine.sourceGroup,Bool.false_eq_true,ite_false,ite_true] using H

end Patience.Orders.Query.RecipeExchangeRecordMachine
