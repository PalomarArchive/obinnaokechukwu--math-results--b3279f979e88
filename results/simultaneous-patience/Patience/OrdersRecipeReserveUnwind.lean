module
public import Patience.OrdersRecipeReserveReturnStack

/-! # Actual multiplication at one return from reserveCode
Pop the real pending left-factor frame, preserving its remaining tail.
Physically form the reversed read bank from the popped word and
execute the original source multiplication against the stored right
subtree result. Both input owners remain explicitly live at return. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeReserveUnwind

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Stack := RecipeReserveReturnStack.Stack
abbrev Wire := SqrtSquareWireMachine.Config
abbrev Mul := MultiplicationMachine.Config

inductive Config
  | pop (right : Word) (c : RecipeReserveReturnStack.Config)
  | wire (right : Word) (tail : Stack) (c : Wire)
  | mul (left : Word) (tail : Stack) (c : Mul)
  | done (left right out : Word) (tail : Stack)
deriving DecidableEq, Repr

abbrev Control := RecipeReserveReturnStack.Phase ⊕
  (SqrtSquareWireMachine.Phase ⊕ ((MultiplicationMachine.Phase × AdditionMachine.Control) ⊕ Unit))

def control : Config → Control
  | .pop _ c => .inl c.pc
  | .wire _ _ c => .inr (.inl c.pc)
  | .mul _ _ c => .inr (.inr (.inl (c.pc,c.sub.pc)))
  | .done _ _ _ _ => .inr (.inr (.inr ()))

def step : Config → Config
  | .pop y ⟨.done,x,tail⟩ => .wire y tail (SqrtSquareWireMachine.start x)
  | .pop y c => .pop y (RecipeReserveReturnStack.step c)
  | .wire y tail ⟨.done,x,[],rev⟩ => .mul x tail (MultiplicationMachine.start rev y)
  | .wire y tail c => .wire y tail (SqrtSquareWireMachine.step c)
  | .mul x tail ⟨.done,[],y,out,[],[],⟨.done,[],[],[]⟩⟩ => .done x y out tail
  | .mul x tail c => .mul x tail (MultiplicationMachine.step c)
  | c => c

def start (tail : Stack) (right : Word) : Config := .pop right ⟨.readStack,[],tail⟩

def result : Config → Option (Word × Stack)
  | .done _ _ out tail => some (out,tail)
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

theorem pop_lift (y : Word) (k : ℕ) (q z : RecipeReserveReturnStack.Config)
    (h : RecipeReserveReturnStack.run k q=z) : Within k (.pop y q) (.pop y z) := by
  refine lift (.pop y) RecipeReserveReturnStack.run RecipeReserveReturnStack.step
    (fun c => c.pc=.done) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · intro c h
    simp only [RecipeReserveReturnStack.step,h]
  · intro c hc
    rcases c with ⟨pc,x,s⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem wire_lift (y : Word) (tail : Stack) (n : ℕ) (q z : Wire)
    (h : SqrtSquareWireMachine.run n q=z) : Within n (.wire y tail q) (.wire y tail z) := by
  let stop : Wire → Prop := fun c => ∃ t rev, c=⟨.done,t,[],rev⟩
  refine lift (.wire y tail) SqrtSquareWireMachine.run SqrtSquareWireMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · rintro c ⟨t,rev,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,t,s,v⟩
    cases pc <;> try rfl
    cases s <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem mul_lift (x : Word) (tail : Stack) (n : ℕ) (q z : Mul)
    (h : MultiplicationMachine.run n q=z) : Within n (.mul x tail q) (.mul x tail z) := by
  let stop : Mul → Prop := fun c => ∃ a y, c=⟨.done,[],a,y,[],[],MultiplicationMachine.cleanInner⟩
  refine lift (.mul x tail) MultiplicationMachine.run MultiplicationMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · rintro c ⟨a,y,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,rem,a,y,u,v,⟨sp,i,acc,out⟩⟩
    cases pc <;> try rfl
    cases rem <;> cases u <;> cases v <;> try rfl
    cases sp <;> try rfl
    cases i <;> cases acc <;> cases out <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

def price (w : ℕ) := 20*w^2+24*w+9

theorem physical_unwind {w x y : ℕ} (tail : Stack) (hx : x<2^w) (hy : y<2^w) (hxy : x*y<2^w) :
    Within (price w)
      (start (RecipeReserveReturnStack.frame (bits w x) tail) (bits w y))
      (.done (bits w x) (bits w y) (bits w (x*y)) tail) := by
  let a := bits w x
  let b := bits w y
  have hp := RecipeReserveReturnStack.physical_pop a tail
  simp only [a,bits_length] at hp
  have h0 := pop_lift b _ _ _ hp
  have e0 : step (.pop b ⟨.done,a,tail⟩)=.wire b tail (SqrtSquareWireMachine.start a) := rfl
  have hw := SqrtSquareWireMachine.physical_square_wires a
  simp only [a,bits_length] at hw
  have h1 := wire_lift b tail _ _ _ hw
  have e1 : step (.wire b tail ⟨.done,a,[],a.reverse⟩)=
      .mul a tail (MultiplicationMachine.start a.reverse b) := rfl
  have h2 := mul_lift a tail _ _ _ (MultiplicationMachine.mulW_input_value w x y hx hy hxy)
  have e2 : step (.mul a tail ⟨.done,[],b,bits w (x*y),[],[],MultiplicationMachine.cleanInner⟩)=
      .done a b (bits w (x*y)) tail := rfl
  have h := join (join (join (join (join h0 (one e0)) h1) (one e1)) h2) (one e2)
  simpa only [price,start,a,b,SqrtSquareWireMachine.price,MultiplicationMachine.sameWidth_price,
    show 2*w+1+1+(5*w+2)+1+(20*w^2+17*w+3)+1=20*w^2+24*w+9 by omega] using h

theorem physical_source_unwind {w j n : ℕ} (tail : Stack)
    (h : reserve j (n+1)<2^w) :
    ∃ k≤price w, result (run k
      (start (RecipeReserveReturnStack.frame (bits w (baseFactor j^12)) tail)
        (bits w (reserve (j+1) n))))=some (bits w (reserve j (n+1)),tail) := by
  have hp0 : 0<baseFactor j^12 := by unfold baseFactor; positivity
  have hp1 : 0<reserve (j+1) n := reserve_pos _ _
  have hp := h
  rw [reserve_succ] at hp
  have hx := (Nat.le_mul_of_pos_right (baseFactor j^12) hp1).trans_lt hp
  have hy := (Nat.le_mul_of_pos_left (reserve (j+1) n) hp0).trans_lt hp
  obtain ⟨k,hk,he⟩ := physical_unwind tail hx hy hp
  exact ⟨k,hk,by rw [he,reserve_succ]; rfl⟩

end Patience.Orders.Query.RecipeReserveUnwind
