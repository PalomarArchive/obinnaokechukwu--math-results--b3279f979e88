module
public import Patience.OrdersRecipeExchangeSmallPower

/-! # Literal exchange arithmetic for stored base and raised operands
Use the two finite source exponents 12-m and m and actual binary
schoolbook product. Both original factor owners are kept at the
return; only the two powered operands enter the final multiplier. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeExchangeArithmetic

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Power := RecipeExchangeSmallPower.Config
abbrev Wire := SqrtSquareWireMachine.Config
abbrev Mul := MultiplicationMachine.Config

def complement (m : Fin 13) : Fin 13 := ⟨12-m.val,by omega⟩

inductive Config
  | left (m : Fin 13) (raised : Word) (c : Power)
  | right (original powered : Word) (c : Power)
  | wire (base raised y : Word) (c : Wire)
  | mul (base raised x : Word) (c : Mul)
  | done (base raised x y out : Word)
deriving DecidableEq, Repr

abbrev Control := (Fin 13 × RecipeExchangeSmallPower.Control) ⊕
  (RecipeExchangeSmallPower.Control ⊕ (SqrtSquareWireMachine.Phase ⊕
    ((MultiplicationMachine.Phase × AdditionMachine.Control) ⊕ Unit)))

def control : Config → Control
  | .left m _ c => .inl (m,RecipeExchangeSmallPower.control c)
  | .right _ _ c => .inr (.inl (RecipeExchangeSmallPower.control c))
  | .wire _ _ _ c => .inr (.inr (.inl c.pc))
  | .mul _ _ _ c => .inr (.inr (.inr (.inl (c.pc,c.sub.pc))))
  | .done _ _ _ _ _ => .inr (.inr (.inr (.inr ())))

def step : Config → Config
  | .left m b (.power (.done a x)) => .right a x (RecipeExchangeSmallPower.start m b)
  | .left m b c => .left m b (RecipeExchangeSmallPower.step c)
  | .right a x (.power (.done b y)) => .wire a b y (SqrtSquareWireMachine.start x)
  | .right a x c => .right a x (RecipeExchangeSmallPower.step c)
  | .wire a b y ⟨.done,x,[],rev⟩ => .mul a b x (MultiplicationMachine.start rev y)
  | .wire a b y c => .wire a b y (SqrtSquareWireMachine.step c)
  | .mul a b x ⟨.done,[],y,out,[],[],⟨.done,[],[],[]⟩⟩ => .done a b x y out
  | .mul a b x c => .mul a b x (MultiplicationMachine.step c)
  | .done a b x y out => .done a b x y out

def start (m : Fin 13) (a b : Word) : Config := .left m b (RecipeExchangeSmallPower.start (complement m) a)

def result : Config → Option Word
  | .done _ _ _ _ out => some out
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

theorem left_lift (m : Fin 13) (b : Word) (k : ℕ) (q z : Power)
    (h : RecipeExchangeSmallPower.Within k q z) : Within k (.left m b q) (.left m b z) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.left m b) RecipeExchangeSmallPower.run RecipeExchangeSmallPower.step
    (fun c => ∃ a b, c=.power (.done a b)) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨a,b,rfl⟩; rfl)
    (by
      intro c hc
      cases c with
      | power c => cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)
      | _ => rfl) i q z he
  exact ⟨l,hl.trans hi,eq⟩

theorem right_lift (a x : Word) (k : ℕ) (q z : Power)
    (h : RecipeExchangeSmallPower.Within k q z) : Within k (.right a x q) (.right a x z) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.right a x) RecipeExchangeSmallPower.run RecipeExchangeSmallPower.step
    (fun c => ∃ a b, c=.power (.done a b)) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨a,b,rfl⟩; rfl)
    (by
      intro c hc
      cases c with
      | power c => cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)
      | _ => rfl) i q z he
  exact ⟨l,hl.trans hi,eq⟩

theorem wire_lift (a b y : Word) (n : ℕ) (q z : Wire)
    (h : SqrtSquareWireMachine.run n q=z) : Within n (.wire a b y q) (.wire a b y z) := by
  let stop : Wire → Prop := fun c => ∃ t rev, c=⟨.done,t,[],rev⟩
  refine lift (.wire a b y) SqrtSquareWireMachine.run SqrtSquareWireMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · rintro c ⟨t,rev,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,t,s,v⟩
    cases pc <;> try rfl
    cases s <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem mul_lift (a b x : Word) (n : ℕ) (q z : Mul)
    (h : MultiplicationMachine.run n q=z) : Within n (.mul a b x q) (.mul a b x z) := by
  let stop : Mul → Prop := fun c => ∃ a y, c=⟨.done,[],a,y,[],[],MultiplicationMachine.cleanInner⟩
  refine lift (.mul a b x) MultiplicationMachine.run MultiplicationMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · rintro c ⟨a,y,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,rem,a,y,u,v,⟨sp,i,acc,out⟩⟩
    cases pc <;> try rfl
    cases rem <;> cases u <;> cases v <;> try rfl
    cases sp <;> try rfl
    cases i <;> cases acc <;> cases out <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

def price (w : ℕ) (m : Fin 13) := RecipeExchangeSmallPower.price w (complement m)+
  RecipeExchangeSmallPower.price w m+20*w^2+22*w+9

theorem physical_exchange_arithmetic {w a b : ℕ} (m : Fin 13)
    (ha : a<2^w) (hb : b<2^w) (ha' : 0<a) (hb' : 0<b)
    (h : a^(12-m.val)*b^m.val<2^w) :
    Within (price w m) (start m (bits w a) (bits w b))
      (.done (bits w a) (bits w b) (bits w (a^(12-m.val))) (bits w (b^m.val))
        (bits w (a^(12-m.val)*b^m.val))) := by
  let A := bits w a
  let B := bits w b
  let xv := a^(12-m.val)
  let yv := b^m.val
  let x := bits w xv
  let y := bits w yv
  have hx : xv<2^w := (Nat.le_mul_of_pos_right xv (Nat.pow_pos hb')).trans_lt h
  have hy : yv<2^w := (Nat.le_mul_of_pos_left yv (Nat.pow_pos ha')).trans_lt h
  have h0 := left_lift m B _ _ _ (RecipeExchangeSmallPower.physical_power (complement m) ha ha' hx)
  have e0 : step (.left m B (.power (.done A x)))=.right A x (RecipeExchangeSmallPower.start m B) := rfl
  have h1 := right_lift A x _ _ _ (RecipeExchangeSmallPower.physical_power m hb hb' hy)
  have e1 : step (.right A x (.power (.done B y)))=.wire A B y (SqrtSquareWireMachine.start x) := rfl
  have hw := SqrtSquareWireMachine.physical_square_wires x
  simp only [x,bits_length] at hw
  have h2 := wire_lift A B y _ _ _ hw
  have e2 : step (.wire A B y ⟨.done,x,[],x.reverse⟩)=.mul A B x (MultiplicationMachine.start x.reverse y) := rfl
  have h3 := mul_lift A B x _ _ _ (MultiplicationMachine.mulW_input_value w xv yv hx hy h)
  have e3 : step (.mul A B x ⟨.done,[],y,bits w (xv*yv),[],[],MultiplicationMachine.cleanInner⟩)=
    .done A B x y (bits w (xv*yv)) := rfl
  have hh := join (join (join (join (join (join (join h0 (one e0)) h1) (one e1)) h2) (one e2)) h3) (one e3)
  have hc : RecipeExchangeSmallPower.price w (complement m)+1+RecipeExchangeSmallPower.price w m+1+
      SqrtSquareWireMachine.price w+1+MultiplicationMachine.productPrice w w+1=price w m := by
    unfold SqrtSquareWireMachine.price price
    rw [MultiplicationMachine.sameWidth_price]
    omega
  simpa only [hc,start,A,B,x,y,xv,yv] using hh

end Patience.Orders.Query.RecipeExchangeArithmetic
