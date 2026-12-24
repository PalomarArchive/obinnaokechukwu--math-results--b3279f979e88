module
public import Patience.OrdersRecipeReserveMachine

/-! # Actual copy-and-restore for physical unary recipe counters -/
@[expose] public section
namespace Patience.Orders.Query.RecipeUnaryTwinMachine

abbrev Tape := List Unit

inductive Phase | read | putFirst | putSecond | done
deriving DecidableEq, Repr, Fintype

structure Config where
  pc : Phase
  input : Tape
  original : Tape
  duplicate : Tape
deriving DecidableEq, Repr

def step (c : Config) : Config :=
  match c.pc with
  | .read =>
    match c.input with
    | [] => {c with pc := .done}
    | ()::u => {c with pc := .putFirst,input := u}
  | .putFirst => {c with pc := .putSecond,original := ()::c.original}
  | .putSecond => {c with pc := .read,duplicate := ()::c.duplicate}
  | .done => c

def run : ℕ → Config → Config
  | 0,c => c
  | k+1,c => run k (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (u : Tape) : Config := ⟨.read,u,[],[]⟩

theorem physical_scan (n a b : ℕ) :
    run (3*n+1) ⟨.read,List.replicate n (),List.replicate a (),List.replicate b ()⟩=
      ⟨.done,[],List.replicate (n+a) (),List.replicate (n+b) ()⟩ := by
  induction n generalizing a b with
  | zero => simp only [Nat.mul_zero,Nat.zero_add,List.replicate_zero]; rfl
  | succ n ih =>
    rw [show 3*(n+1)+1=3+(3*n+1) by omega,run_add]
    change run (3*n+1) ⟨.read,List.replicate n (),List.replicate (a+1) (),List.replicate (b+1) ()⟩=_
    rw [ih,show n+(a+1)=n+1+a by omega,show n+(b+1)=n+1+b by omega]

theorem physical_copy (n : ℕ) :
    run (3*n+1) (start (List.replicate n ()))=
      ⟨.done,[],List.replicate n (),List.replicate n ()⟩ := by
  simpa only [start,List.replicate_zero,Nat.add_zero] using physical_scan n 0 0

end Patience.Orders.Query.RecipeUnaryTwinMachine

namespace Patience.Orders.Query.RecipeGreedySuffixMachine

open Patience.Orders.Binary

abbrev Tape := List Unit
abbrev Word := List Bool

inductive Config
  | copyLevel (t : Word) (remaining : Tape) (c : RecipeUnaryTwinMachine.Config)
  | copyLength (t : Word) (level copy : Tape) (c : RecipeUnaryTwinMachine.Config)
  | reserve (level remaining : Tape) (c : RecipeReserveMachine.Config)
  | clear (level remaining : Tape) (template suffix : Word) (oldLevel : Tape)
  | done (level remaining : Tape) (template suffix : Word)

abbrev Control := RecipeUnaryTwinMachine.Phase ⊕
  (RecipeUnaryTwinMachine.Phase ⊕ (RecipeReserveMachine.Control ⊕ Bool))

def control : Config → Control
  | .copyLevel _ _ c => .inl c.pc
  | .copyLength _ _ _ c => .inr (.inl c.pc)
  | .reserve _ _ c => .inr (.inr (.inl (RecipeReserveMachine.control c)))
  | .clear _ _ _ _ _ => .inr (.inr (.inr false))
  | .done _ _ _ _ => .inr (.inr (.inr true))

def step : Config → Config
  | .copyLevel t n ⟨.done,[],j,j'⟩ => .copyLength t j j' (RecipeUnaryTwinMachine.start n)
  | .copyLevel t n c => .copyLevel t n (RecipeUnaryTwinMachine.step c)
  | .copyLength t j j' ⟨.done,[],n,n'⟩ => .reserve j n (RecipeReserveMachine.start (()::j') n' t)
  | .copyLength t j j' c => .copyLength t j j' (RecipeUnaryTwinMachine.step c)
  | .reserve j n (.done p z []) => .clear j n p.template z p.level
  | .reserve j n c => .reserve j n (RecipeReserveMachine.step c)
  | .clear j n t z (()::u) => .clear j n t z u
  | .clear j n t z [] => .done j n t z
  | q => q

def start (j n : Tape) (t : Word) : Config := .copyLevel t n (RecipeUnaryTwinMachine.start j)

def result : Config → Option Word
  | .done _ _ _ z => some z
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

theorem twin_lift (f : RecipeUnaryTwinMachine.Config → Config)
    (h : ∀ c, (∀ a b, c≠⟨.done,[],a,b⟩) → step (f c)=f (RecipeUnaryTwinMachine.step c))
    (k : ℕ) (q z : RecipeUnaryTwinMachine.Config) (hq : RecipeUnaryTwinMachine.run k q=z) :
    Within k (f q) (f z) := by
  refine lift f RecipeUnaryTwinMachine.run RecipeUnaryTwinMachine.step
    (fun c => ∃ a b, c=⟨.done,[],a,b⟩) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z hq
  · rintro c ⟨a,b,rfl⟩
    rfl
  · intro c hc
    exact h c (fun a b he => hc ⟨a,b,he⟩)

theorem reserve_lift (j n : Tape) (k : ℕ) (q z : RecipeReserveMachine.Config)
    (h : RecipeReserveMachine.Within k q z) : Within k (.reserve j n q) (.reserve j n z) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.reserve j n) RecipeReserveMachine.run RecipeReserveMachine.step
    (fun c => ∃ p a, c=.done p a []) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨p,a,rfl⟩; rfl)
    (by
      intro c hc
      cases c with
      | done p a s => cases s <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)
      | _ => rfl) i q z he
  exact ⟨l,hl.trans hi,eq⟩

theorem actual_clear (j n : Tape) (t z : Word) (u : Tape) :
    run (u.length+1) (.clear j n t z u)=.done j n t z := by
  induction u with
  | nil => rfl
  | cons x u ih => cases x; exact ih

def price (w j n : ℕ) := RecipeReserveMachine.price w (j+1) n+4*(j+n)+8

theorem physical_suffix {w : ℕ} (j n : ℕ) (t : Word) (ht : t.length=w) (h : reserve (j+1) n<2^w) :
    Within (price w j n) (start (List.replicate j ()) (List.replicate n ()) t)
      (.done (List.replicate j ()) (List.replicate n ()) t (bits w (reserve (j+1) n))) := by
  let a := List.replicate j ()
  let b := List.replicate n ()
  let x := bits w (reserve (j+1) n)
  let u := List.replicate (j+1+n) ()
  have J (c : RecipeUnaryTwinMachine.Config) (hc : ∀ a' b', c≠⟨.done,[],a',b'⟩) :
      step (.copyLevel t b c)=.copyLevel t b (RecipeUnaryTwinMachine.step c) := by
    rcases c with ⟨pc,r,a',b'⟩
    cases pc <;> try rfl
    cases r <;> first | rfl | exact False.elim (hc _ _ rfl)
  have N (c : RecipeUnaryTwinMachine.Config) (hc : ∀ a' b', c≠⟨.done,[],a',b'⟩) :
      step (.copyLength t a a c)=.copyLength t a a (RecipeUnaryTwinMachine.step c) := by
    rcases c with ⟨pc,r,a',b'⟩
    cases pc <;> try rfl
    cases r <;> first | rfl | exact False.elim (hc _ _ rfl)
  have h0 := twin_lift (.copyLevel t b) J _ _ _ (RecipeUnaryTwinMachine.physical_copy j)
  have e0 : step (.copyLevel t b ⟨.done,[],a,a⟩)=.copyLength t a a (RecipeUnaryTwinMachine.start b) := rfl
  have h1 := twin_lift (.copyLength t a a) N _ _ _ (RecipeUnaryTwinMachine.physical_copy n)
  have e1 : step (.copyLength t a a ⟨.done,[],b,b⟩)=.reserve a b (RecipeReserveMachine.start (()::a) b t) := rfl
  have h2 := reserve_lift a b _ _ _ (RecipeReserveMachine.physical_reserve t ht (j+1) n h)
  have e2 : step (.reserve a b (.done ⟨u,t⟩ x []))=.clear a b t x u := rfl
  have hh := actual_clear a b t x u
  simp only [u,List.length_replicate] at hh
  have h3 : Within (j+1+n+1) _ _ := ⟨_,le_rfl,hh⟩
  have H := join (join (join (join (join (join h0 (one e0)) h1) (one e1)) h2) (one e2)) h3
  have he : 3*j+1+1+(3*n+1)+1+(RecipeReserveMachine.price w (j+1) n+1)+1+(j+1+n+1)=price w j n := by
    unfold price; omega
  simpa only [he,start,a,b,x] using H

theorem physical_source_suffix (L R j n : ℕ) (h : j+1+n≤L) (t : Word) (ht : t.length=W L R) :
    let w := W L R
    Within (price w j n) (start (List.replicate j ()) (List.replicate n ()) t)
      (.done (List.replicate j ()) (List.replicate n ()) t (bits w (reserveCode (j+1) n).val)) := by
  have hb := (reserveCode_width (j+1) n L h).trans_le (Nat.pow_le_pow_right (by decide) (stockWidth L R))
  rw [reserveCode_val] at hb ⊢
  exact physical_suffix j n t ht hb

end Patience.Orders.Query.RecipeGreedySuffixMachine
