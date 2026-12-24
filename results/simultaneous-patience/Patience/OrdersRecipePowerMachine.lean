module
public import Patience.OrdersCapArithmeticMachine

/-! # Source powW in actual finite stacks
One physical unary exponent token selects one source multiplication.
The current result is physically wired to the source schoolbook
multiplication, the original base remains live, and the previous
accumulator is popped before the next step. The width-sized one is
generated from the actual initial base word. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePowerMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Literal := SpanWordTransformMachine.Config
abbrev Wire := SqrtSquareWireMachine.Config
abbrev Mul := MultiplicationMachine.Config

inductive Config
  | seed (exponent : List Unit) (c : Literal)
  | ready (exponent : List Unit) (base acc : Word)
  | wire (exponent : List Unit) (base : Word) (c : Wire)
  | mul (exponent : List Unit) (old : Word) (c : Mul)
  | clear (exponent : List Unit) (base acc old : Word)
  | done (base acc : Word)
deriving DecidableEq, Repr

abbrev Control := SpanWordTransformMachine.Phase ⊕
  (SqrtSquareWireMachine.Phase ⊕ ((MultiplicationMachine.Phase × AdditionMachine.Control) ⊕ Fin 3))

def control : Config → Control
  | .seed _ c => .inl c.pc
  | .wire _ _ c => .inr (.inl c.pc)
  | .mul _ _ c => .inr (.inr (.inl (c.pc,c.sub.pc)))
  | .ready .. => .inr (.inr (.inr 0))
  | .clear .. => .inr (.inr (.inr 1))
  | .done .. => .inr (.inr (.inr 2))

def step : Config → Config
  | .seed n c =>
    match c with
    | ⟨.done,b,[],[],one⟩ => .ready n b one
    | _ => .seed n (SpanWordTransformMachine.step c)
  | .ready n b x =>
    match n with
    | [] => .done b x
    | _::ns => .wire ns b (SqrtSquareWireMachine.start x)
  | .wire n b c =>
    match c with
    | ⟨.done,x,[],rev⟩ => .mul n x (MultiplicationMachine.start rev b)
    | _ => .wire n b (SqrtSquareWireMachine.step c)
  | .mul n old c =>
    match c with
    | ⟨.done,[],b,acc,[],[],⟨.done,[],[],[]⟩⟩ => .clear n b acc old
    | _ => .mul n old (MultiplicationMachine.step c)
  | .clear n b acc old =>
    match old with
    | [] => .ready n b acc
    | _::xs => .clear n b acc xs
  | .done b x => .done b x

def start (exponent : List Unit) (b : Word) : Config :=
  .seed exponent (SpanWordTransformMachine.start (.literal 1) b)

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

theorem seed_lift (u : List Unit) (n : ℕ) (q z : Literal)
    (h : SpanWordTransformMachine.run n q=z) : Within n (.seed u q) (.seed u z) := by
  refine lift (.seed u) SpanWordTransformMachine.run SpanWordTransformMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [SpanWordTransformMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,i,s,r,o⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem wire_lift (u : List Unit) (b : Word) (n : ℕ) (q z : Wire)
    (h : SqrtSquareWireMachine.run n q=z) : Within n (.wire u b q) (.wire u b z) := by
  refine lift (.wire u b) SqrtSquareWireMachine.run SqrtSquareWireMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [SqrtSquareWireMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,x,s,r⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem mul_lift (u : List Unit) (b : Word) (n : ℕ) (q z : Mul)
    (h : MultiplicationMachine.run n q=z) : Within n (.mul u b q) (.mul u b z) := by
  refine lift (.mul u b) MultiplicationMachine.run MultiplicationMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [MultiplicationMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,i,y,a,s,p,sub⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem clear_input (u : List Unit) (b a old : Word) :
    run (old.length+1) (.clear u b a old)=.ready u b a := by
  induction old with
  | nil => rfl
  | cons x xs ih => exact ih

def localPrice (w : ℕ) := 20*w^2+23*w+9

theorem physical_mul_step {w b a : ℕ} (hb : b<2^w) (ha : a<2^w) (h : a*b<2^w)
    (u : List Unit) :
    Within (localPrice w) (.ready (()::u) (bits w b) (bits w a))
      (.ready u (bits w b) (bits w (a*b))) := by
  have hs := SqrtSquareWireMachine.physical_square_wires (bits w a)
  simp only [bits_length] at hs
  have h0 : step (.ready (()::u) (bits w b) (bits w a))=
      .wire u (bits w b) (SqrtSquareWireMachine.start (bits w a)) := rfl
  have h1 := wire_lift u (bits w b) _ _ _ hs
  have h2 : step (.wire u (bits w b) ⟨.done,bits w a,[],(bits w a).reverse⟩)=
      .mul u (bits w a) (MultiplicationMachine.start (bits w a).reverse (bits w b)) := rfl
  have h3 := mul_lift u (bits w a) _ _ _ (MultiplicationMachine.mulW_input_value w a b ha hb h)
  have h4 : step (.mul u (bits w a)
      ⟨.done,[],bits w b,bits w (a*b),[],[],MultiplicationMachine.cleanInner⟩)=
      .clear u (bits w b) (bits w (a*b)) (bits w a) := rfl
  have hc := clear_input u (bits w b) (bits w (a*b)) (bits w a)
  simp only [bits_length] at hc
  have h5 : Within (w+1) (.clear u (bits w b) (bits w (a*b)) (bits w a))
      (.ready u (bits w b) (bits w (a*b))) := ⟨w+1,le_rfl,hc⟩
  have he := join (join (join (join (join (one h0) h1) (one h2)) h3) (one h4)) h5
  simpa only [SqrtSquareWireMachine.price,MultiplicationMachine.sameWidth_price,localPrice,
    show 1+(5*w+2)+1+(20*w^2+17*w+3)+1+(w+1)=20*w^2+23*w+9 by omega] using he

theorem physical_pow_prefix {w b a n : ℕ} (hb : b<2^w) (h0 : 0<b)
    (hf : a*b^n<2^w) :
    Within (n*localPrice w+1) (.ready (List.replicate n ()) (bits w b) (bits w a))
      (.done (bits w b) (bits w (a*b^n))) := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero,Nat.mul_one,Nat.zero_mul,Nat.zero_add]
    exact one rfl
  | succ n ih =>
    have e : a*b^(n+1)=(a*b)*b^n := by rw [pow_succ]; ring
    rw [e] at hf
    have hn : 0<b^n := Nat.pow_pos h0
    have hm : a*b<2^w := (Nat.le_mul_of_pos_right _ hn).trans_lt hf
    have ha : a<2^w := (Nat.le_mul_of_pos_right _ h0).trans_lt hm
    have hp := physical_mul_step hb ha hm (List.replicate n ())
    have ht := ih hf
    rw [e,show (n+1)*localPrice w+1=localPrice w+(n*localPrice w+1) by rw [Nat.succ_mul]; omega]
    simpa only [List.replicate_succ] using join hp ht

def price (w n : ℕ) := n*localPrice w+7*w+5

theorem physical_powW {w b n : ℕ} (hb : b<2^w) (h0 : 0<b) (hf : b^n<2^w) :
    Within (price w n) (start (List.replicate n ()) (bits w b))
      (.done (bits w b) (bits w (powW w b n).1)) := by
  have h1 := SpanWordTransformMachine.literal_input 1 (bits w b)
  simp only [bits_length] at h1
  have h := seed_lift (List.replicate n ()) _ _ _ h1
  have he : step (.seed (List.replicate n ()) ⟨.done,bits w b,[],[],bits w 1⟩)=
    .ready (List.replicate n ()) (bits w b) (bits w 1) := rfl
  have hp := physical_pow_prefix (a := 1) hb h0 (by simpa only [Nat.one_mul] using hf)
  rw [powW_spec w b n h0 hb hf]
  have hz := join (join h (one he)) hp
  simpa only [SpanWordTransformMachine.price,price,start,Nat.one_mul,
    show 7*w+3+1+(n*localPrice w+1)=n*localPrice w+7*w+5 by omega] using hz

end Patience.Orders.Query.RecipePowerMachine
