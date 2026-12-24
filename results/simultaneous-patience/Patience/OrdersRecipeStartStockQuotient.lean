module
public import Patience.OrdersRecipeReserveMachine

/-! # Actual generated-stock quotient and remainder of startStock
Compute the real source reserve at the selected level; physically wire
the stored cap and use the original long-division implementation.
The returned frame contains the same cap, actual stock divisor and
actual quotient/remainder. No numeric gate subtotal is used. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeStartStockQuotient

open Patience.Orders.Binary

abbrev Tape := List Unit
abbrev Word := List Bool
abbrev Held := RecipeReserveMachine.Kept

inductive Config
  | reserve (cap : Word) (c : RecipeReserveMachine.Config)
  | widen (p : Held) (cap : Word) (c : CapWidthMachine.Config)
  | wire (p : Held) (stock : Word) (width : Tape) (c : SqrtSquareWireMachine.Config)
  | divide (p : Held) (cap : Word) (width : Tape) (c : DivisionMachine.Config)
  | done (p : Held) (cap stock quotient remainder : Word) (width : Tape)
deriving DecidableEq, Repr

abbrev Control := RecipeReserveMachine.Control ⊕
  ((CapWidthMachine.Phase × Fin 4) ⊕
    (SqrtSquareWireMachine.Phase ⊕ ((DivisionMachine.Phase × ConditionalMachine.Control) ⊕ Unit)))

def control : Config → Control
  | .reserve _ c => .inl (RecipeReserveMachine.control c)
  | .widen _ _ c => .inr (.inl (c.pc,c.bump))
  | .wire _ _ _ c => .inr (.inr (.inl c.pc))
  | .divide _ _ _ c => .inr (.inr (.inr (.inl (c.pc,c.sub.pc))))
  | .done _ _ _ _ _ _ => .inr (.inr (.inr (.inr ())))

def step : Config → Config
  | .reserve x (.done p a []) => .widen p x (CapWidthMachine.start 1 a)
  | .reserve x c => .reserve x (RecipeReserveMachine.step c)
  | .widen p x ⟨.done,_,[],[],a,width⟩ => .wire p a width (SqrtSquareWireMachine.start x)
  | .widen p x c => .widen p x (CapWidthMachine.step c)
  | .wire p a width ⟨.done,x,[],rev⟩ => .divide p x width (DivisionMachine.start rev a)
  | .wire p a width c => .wire p a width (SqrtSquareWireMachine.step c)
  | .divide p x width ⟨.done,[],a,q,r,[],[],⟨.done,[],[],[],[]⟩⟩ => .done p x a q r width
  | .divide p x width c => .divide p x width (DivisionMachine.step c)
  | .done p x a q r width => .done p x a q r width

def start (n : Tape) (t x : Word) : Config := .reserve x (RecipeReserveMachine.start [] n t)

def result : Config → Option (Word × Word)
  | .done _ _ _ q r _ => some (q,r)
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

theorem widen_lift (p : Held) (x : Word) (k : ℕ) (q z : CapWidthMachine.Config)
    (h : CapWidthMachine.run k q=z) : Within k (.widen p x q) (.widen p x z) := by
  let stop : CapWidthMachine.Config → Prop := fun c => ∃ b a w, c=⟨.done,b,[],[],a,w⟩
  refine lift (.widen p x) CapWidthMachine.run CapWidthMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨b,a,w,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,b,i,s,a,w⟩
    cases pc <;> try rfl
    cases i <;> cases s <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)

theorem wire_lift (p : Held) (a : Word) (u : Tape) (k : ℕ) (q z : SqrtSquareWireMachine.Config)
    (h : SqrtSquareWireMachine.run k q=z) : Within k (.wire p a u q) (.wire p a u z) := by
  let stop : SqrtSquareWireMachine.Config → Prop := fun c => ∃ t rev, c=⟨.done,t,[],rev⟩
  refine lift (.wire p a u) SqrtSquareWireMachine.run SqrtSquareWireMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨t,rev,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,t,s,v⟩
    cases pc <;> try rfl
    cases s <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem divide_lift (p : Held) (x : Word) (u : Tape) (k : ℕ) (q z : DivisionMachine.Config)
    (h : DivisionMachine.run k q=z) : Within k (.divide p x u q) (.divide p x u z) := by
  let stop : DivisionMachine.Config → Prop := fun c =>
    ∃ a q r, c=⟨.done,[],a,q,r,[],[],DivisionMachine.cleanInner⟩
  refine lift (.divide p x u) DivisionMachine.run DivisionMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨a,q,r,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,i,a,q,r,u,v,⟨sp,si,so,sd,sb⟩⟩
    cases pc <;> try rfl
    cases i <;> cases u <;> cases v <;> try rfl
    cases sp <;> try rfl
    cases si <;> cases so <;> cases sd <;> cases sb <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)

def price (w n : ℕ) := RecipeReserveMachine.price w 0 n+22*w^2+52*w+20

theorem physical_quotient {w : ℕ} (t : Word) (ht : t.length=w) (R n : ℕ)
    (hx : R<2^w) (hs : stock n<2^w) :
    Within (price w n) (start (List.replicate n ()) t (bits w R))
      (.done ⟨List.replicate n (),t⟩ (bits w R) (bits (w+1) (stock n)) (bits w (R/stock n))
        (bits (w+1) (R%stock n)) (List.replicate (w+1) ())) := by
  let x := bits w R
  let a := bits (w+1) (stock n)
  let u := List.replicate (w+1) ()
  let p : Held := ⟨List.replicate n (),t⟩
  have h0 := RecipeReserveMachine.physical_reserve t ht 0 n (by simpa only [reserve_zero] using hs)
  simp only [Nat.zero_add,reserve_zero] at h0
  have h1 := reserve_lift x _ _ _ h0
  have e0 : step (.reserve x (.done p (bits w (stock n)) []))=.widen p x
    (CapWidthMachine.start 1 (bits w (stock n))) := rfl
  have hW := widen_lift p x _ _ _ (CapWidthMachine.widens 1 hs)
  have eW : step (.widen p x ⟨.done,1,[],[],a,u⟩)=.wire p a u (SqrtSquareWireMachine.start x) := rfl
  have hw := SqrtSquareWireMachine.physical_square_wires x
  simp only [x,bits_length] at hw
  have h2 := wire_lift p a u _ _ _ hw
  have e1 : step (.wire p a u ⟨.done,x,[],x.reverse⟩)=.divide p x u (DivisionMachine.start x.reverse a) := rfl
  have hd := DivisionMachine.quotient_remainder_input_correct w (stock n) (stock_pos n) hs x
  simp only [x,bits_length,value_bits hx] at hd
  have h3 := divide_lift p x u _ _ _ hd
  have e2 : step (.divide p x u ⟨.done,[],a,bits w (R/stock n),bits (w+1) (R%stock n),[],[],
      DivisionMachine.cleanInner⟩)=
    .done p x a (bits w (R/stock n)) (bits (w+1) (R%stock n)) u := rfl
  have hh := join (join (join (join (join (join (join h1 (one e0)) hW) (one eW)) h2) (one e1)) h3) (one e2)
  simpa only [price,start,x,a,p,u,List.replicate_zero,SqrtSquareWireMachine.price,CapWidthMachine.price,
    show (1 : Fin 4).val=1 from rfl,DivisionMachine.sameWidth_price,
    show RecipeReserveMachine.price w 0 n+1+1+(5*w+2*1+3)+1+(5*w+2)+1+(22*w^2+42*w+8)+1=
      RecipeReserveMachine.price w 0 n+22*w^2+52*w+20 by omega] using hh

theorem physical_source_quotient (L R n : ℕ) (hn : n≤L) (t : Word) (ht : t.length=W L R) :
    let w := W L R
    Within (price w n) (start (List.replicate n ()) t (bits w R))
      (.done ⟨List.replicate n (),t⟩ (bits w R) (bits (w+1) (stock n))
          (bits w (pairAddress w R (stock n)).1.1) (bits (w+1) (pairAddress w R (stock n)).1.2) (List.replicate (w+1) ())) := by
  have h := reserveCode_width 0 n L (by simpa only [Nat.zero_add] using hn)
  rw [reserveCode_val,reserve_zero] at h
  have hs := h.trans_le (Nat.pow_le_pow_right (by decide) (stockWidth L R))
  have hd := pairAddress_spec (capWidth L R) (stock_pos n) hs
  simpa only [hd] using physical_quotient t ht R n (capWidth L R) hs

end Patience.Orders.Query.RecipeStartStockQuotient
