module
public import Patience.OrdersRecipeFixedRecordMachine

/-! # Physical reversal of finite chosen-digit symbols -/
@[expose] public section
namespace Patience.Orders.Query.RecipeDigitReverseMachine

abbrev Digit := Fin 13
abbrev Digits := List Digit

inductive Phase | read | push (m : Digit) | done
deriving DecidableEq, Repr

private def code : Phase → Fin 3 × Digit
  | .read => (0,0)
  | .push m => (1,m)
  | .done => (2,0)

instance : Finite Phase := Finite.of_injective code (by
  intro a b h; cases a <;> cases b <;> simp_all [code,Prod.ext_iff])

structure Config where
  pc : Phase
  input : Digits
  output : Digits
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .read =>
    match c.input with
    | [] => ⟨.done,[],c.output⟩
    | d::ds => ⟨.push d,ds,c.output⟩
  | .push d => ⟨.read,c.input,d::c.output⟩
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | k+1,c => run k (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (d : Digits) : Config := ⟨.read,d,[]⟩

theorem physical_reverse (d out : Digits) :
    run (2*d.length+1) ⟨.read,d,out⟩=⟨.done,[],d.reverse++out⟩ := by
  induction d generalizing out with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) ⟨.read,xs,x::out⟩=_
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem physical_source (d : Digits) :
    run (2*d.length+1) (start d)=⟨.done,[],d.reverse⟩ := by
  simpa only [start,List.append_nil] using physical_reverse d []

end Patience.Orders.Query.RecipeDigitReverseMachine

/-! # Physical emission of the original two-factor prefix -/
namespace Patience.Orders.Query.RecipeTwoPrefixRecordsMachine

abbrev Tape := List Unit
abbrev Word := List Bool
abbrev Payload := List TensorStreamGenerator.Symbol

inductive Config
  | ready (n : Tape) (t : Word) (out : Payload)
  | write (n : Tape) (c : RecipeFixedRecordMachine.Config)
  | done (t : Word) (out : Payload)

abbrev Control := Bool ⊕ RecipeFixedRecordMachine.Control

def control : Config → Control
  | .ready _ _ _ => .inl false
  | .write _ c => .inr (RecipeFixedRecordMachine.control c)
  | .done _ _ => .inl true

def step : Config → Config
  | .ready (()::u) t out => .write u (RecipeFixedRecordMachine.start .two t out)
  | .ready [] t out => .done t out
  | .write u (.done t o) => .ready u t o
  | .write u c => .write u (RecipeFixedRecordMachine.step c)
  | c => c

def result : Config → Option (Word × Payload)
  | .done t o => some (t,o)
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

theorem write_lift (u : Tape) (k : ℕ) (q z : RecipeFixedRecordMachine.Config)
    (h : RecipeFixedRecordMachine.Within k q z) : Within k (.write u q) (.write u z) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.write u) RecipeFixedRecordMachine.run RecipeFixedRecordMachine.step
    (fun c => ∃ t o, c=.done t o) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨t,o,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) i q z he
  exact ⟨l,hl.trans hi,eq⟩

def price (s n : ℕ) := n*(RecipeFixedRecordMachine.price s+2)+1

theorem physical_prefix {w : ℕ} (t : Word) (ht : t.length=w+1) (tail : Payload) (n : ℕ) :
    Within (price (w+1) n) (.ready (List.replicate n ()) t tail)
      (.done t (TensorStreamGenerator.input w (List.replicate n Factor.two)++tail)) := by
  let s := w+1
  induction n generalizing tail with
  | zero =>
    simpa only [price,Nat.zero_mul,Nat.zero_add,List.replicate_zero,TensorStreamGenerator.input,List.nil_append]
      using (show Within 1 (.ready [] t tail) (.done t tail) from one rfl)
  | succ n ih =>
    let u := List.replicate n ()
    let x := TensorStreamGenerator.inputRecord w .two++tail
    have e0 : step (.ready (()::u) t tail)=.write u (RecipeFixedRecordMachine.start .two t tail) := rfl
    have h0 := write_lift u _ _ _ (RecipeFixedRecordMachine.physical_fixed_record .two t ht tail)
    have e1 : step (.write u (.done t x))=.ready u t x := rfl
    have H := join (join (join (one e0) h0) (one e1)) (ih x)
    have hprice : 1+RecipeFixedRecordMachine.price s+1+price s n=price s (n+1) := by
      unfold price
      rw [Nat.succ_mul n (RecipeFixedRecordMachine.price s+2)]
      omega
    rw [hprice] at H
    simpa only [s,u,x,List.replicate_succ,TensorStreamGenerator.input,List.append_assoc] using H

end Patience.Orders.Query.RecipeTwoPrefixRecordsMachine
