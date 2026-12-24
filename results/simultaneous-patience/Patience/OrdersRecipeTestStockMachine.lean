module
public import Patience.OrdersRecipeReserveMachine

/-! # Exact physical source testStock on a prepared width frame
Compute the literal reserve(0,n), compare it to the stored cap through
the source ripple borrow, and retire both spent comparator operands.
The actual cap, template and physical returned level are kept. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTestStockMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit
abbrev Held := RecipeReserveMachine.Kept

inductive Config
  | reserve (cap : Word) (c : RecipeReserveMachine.Config)
  | packet (p : Held) (c : SpanPacketMachine.Config)
  | compare (p : Held) (cap stock : Word) (c : ConditionalMachine.Config)
  | clear (p : Held) (cap stock selected : Word) (fits : Bool)
  | done (p : Held) (cap : Word) (fits : Bool)
deriving DecidableEq, Repr

abbrev Control := RecipeReserveMachine.Control ⊕
  (SpanPacketMachine.Control ⊕ (ConditionalMachine.Control ⊕ Bool ⊕ Bool))

def control : Config → Control
  | .reserve _ c => .inl (RecipeReserveMachine.control c)
  | .packet _ c => .inr (.inl (SpanPacketMachine.control c))
  | .compare _ _ _ c => .inr (.inr (.inl c.pc))
  | .clear _ _ _ _ b => .inr (.inr (.inr (.inl b)))
  | .done _ _ b => .inr (.inr (.inr (.inr b)))

def step : Config → Config
  | .reserve x (.done p a []) => .packet p (SpanPacketMachine.start false x a)
  | .reserve x c => .reserve x (RecipeReserveMachine.step c)
  | .packet p ⟨.done,_,x,a,[],[],[],d⟩ => .compare p x a (ConditionalMachine.start d)
  | .packet p c => .packet p (SpanPacketMachine.step c)
  | .compare p x a ⟨.done,[],[],[],b::selected⟩ => .clear p x a selected b
  | .compare p x a c => .compare p x a (ConditionalMachine.step c)
  | .clear p x (_::a) s b => .clear p x a s b
  | .clear p x [] (_::s) b => .clear p x [] s b
  | .clear p x [] [] b => .done p x b
  | .done p x b => .done p x b

def start (n : Tape) (t x : Word) : Config := .reserve x (RecipeReserveMachine.start [] n t)

def result : Config → Option Bool
  | .done _ _ b => some b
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

theorem reserve_lift (r : Word) (k : ℕ) (q z : RecipeReserveMachine.Config)
    (h : RecipeReserveMachine.Within k q z) : Within k (.reserve r q) (.reserve r z) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.reserve r) RecipeReserveMachine.run RecipeReserveMachine.step
    (fun c => ∃ p a, c=.done p a []) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨p,a,rfl⟩; rfl)
    (by
      intro c hc
      cases c with
      | done p a s => cases s <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)
      | _ => rfl) i q z he
  exact ⟨l,hl.trans hi,eq⟩

theorem packet_lift (p : Held) (k : ℕ) (q z : SpanPacketMachine.Config)
    (h : SpanPacketMachine.run k q=z) : Within k (.packet p q) (.packet p z) := by
  let stop : SpanPacketMachine.Config → Prop := fun c =>
    ∃ b x a d, c=⟨.done,b,x,a,[],[],[],d⟩
  refine lift (.packet p) SpanPacketMachine.run SpanPacketMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨b,x,a,d,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,b,x,a,t,u,v,d⟩
    cases pc <;> try rfl
    cases t <;> cases u <;> cases v <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,rfl⟩)

theorem compare_lift (p : Held) (x a : Word) (k : ℕ) (q z : ConditionalMachine.Config)
    (h : ConditionalMachine.run k q=z) : Within k (.compare p x a q) (.compare p x a z) := by
  let stop : ConditionalMachine.Config → Prop := fun c => ∃ b d, c=⟨.done,[],[],[],b::d⟩
  refine lift (.compare p x a) ConditionalMachine.run ConditionalMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨b,d,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,i,s,t,out⟩
    cases pc <;> try rfl
    cases i <;> cases s <;> cases t <;> cases out <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem physical_clear (p : Held) (x a s : Word) (b : Bool) :
    run (a.length+s.length+1) (.clear p x a s b)=.done p x b := by
  induction a with
  | cons u a ih =>
    rw [List.length_cons,show a.length+1+s.length+1=(a.length+s.length+1)+1 by omega]
    exact ih
  | nil =>
    simp only [List.length_nil,Nat.zero_add]
    induction s with
    | nil => rfl
    | cons u s ih => exact ih

def price (w n : ℕ) := RecipeReserveMachine.price w 0 n+23*w+13

theorem physical_trial {w : ℕ} (t : Word) (ht : t.length=w) (R n : ℕ)
    (hx : R<2^w) (hs : stock n<2^w) :
    Within (price w n) (start (List.replicate n ()) t (bits w R))
      (.done ⟨List.replicate n (),t⟩ (bits w R) (decide (stock n≤R))) := by
  let x := bits w R
  let a := bits w (stock n)
  let p : Held := ⟨List.replicate n (),t⟩
  let b := decide (stock n≤R)
  let s := bits w (if R<stock n then R else R-stock n)
  let packet := ConditionalMachine.interleave x a
  have h0 := RecipeReserveMachine.physical_reserve t ht 0 n (by simpa only [reserve_zero] using hs)
  simp only [Nat.zero_add,reserve_zero] at h0
  have h1 := reserve_lift x _ _ _ h0
  have e0 : step (.reserve x (.done p a []))=.packet p (SpanPacketMachine.start false x a) := rfl
  have hp := SpanPacketMachine.packet_input false x a (by simp only [x,a,bits_length])
  simp only [x,bits_length,Bool.false_eq_true,ite_false,List.replicate_zero,List.append_nil] at hp
  have h2 := packet_lift p _ _ _ hp
  have e1 : step (.packet p ⟨.done,false,x,a,[],[],[],packet⟩)=.compare p x a (ConditionalMachine.start packet) := rfl
  have h3 := compare_lift p x a _ _ _ (ConditionalMachine.io_correct w R (stock n) hx hs).2
  have e2 : step (.compare p x a ⟨.done,[],[],[],b::s⟩)=.clear p x a s b := rfl
  have he := physical_clear p x a s b
  simp only [a,s,bits_length] at he
  have h4 : Within (w+w+1) _ _ := ⟨_,le_rfl,he⟩
  have hh := join (join (join (join (join (join h1 (one e0)) h2) (one e1)) h3) (one e2)) h4
  simpa only [price,start,x,p,b,List.replicate_zero,SpanPacketMachine.price,Bool.false_eq_true,ite_false,
    show RecipeReserveMachine.price w 0 n+1+1+(14*w+5)+1+(7*w+3)+1+(w+w+1)=
      RecipeReserveMachine.price w 0 n+23*w+13 by omega] using hh

theorem physical_testStock (L R n : ℕ) (hn : n≤L) (t : Word) (ht : t.length=W L R) :
    ∃ k≤price (W L R) n,
      run k (start (List.replicate n ()) t (bits (W L R) R))=
        .done ⟨List.replicate n (),t⟩ (bits (W L R) R) (testStock L R n).1 := by
  have h := reserveCode_width 0 n L (by simpa only [Nat.zero_add] using hn)
  rw [reserveCode_val,reserve_zero] at h
  have hs := h.trans_le (Nat.pow_le_pow_right (by decide) (stockWidth L R))
  rw [(testStock_spec L R n hn).1]
  exact physical_trial t ht R n (capWidth L R) hs

end Patience.Orders.Query.RecipeTestStockMachine
