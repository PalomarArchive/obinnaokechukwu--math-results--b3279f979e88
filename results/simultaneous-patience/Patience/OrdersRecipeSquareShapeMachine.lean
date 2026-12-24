module
public import Patience.OrdersRecipeBinaryPairArithmetic

/-! # Exact physical bodyShapeRun at the raw dimension width
Compute the real source square, addition, literal 3 addition,
saturating padding and order-minus-one in sequence. All operands
move into actual child banks, retaining ownership only where the
child physically returns them. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeSquareShapeMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Result := CapArithmeticMachine.Result
abbrev Wire := SqrtSquareWireMachine.Config
abbrev Mul := MultiplicationMachine.Config
abbrev Pair := RecipeBinaryPairArithmetic.Config
abbrev Key := CapArithmeticMachine.Config

structure Before where
  size : Word
  order : Word
  square : Word
deriving DecidableEq, Repr

structure During where
  order : Word
  square : Word
  subtotal : Word
  three : Word
deriving DecidableEq, Repr

structure After where
  square : Word
  subtotal : Word
  three : Word
  padding : Result
deriving DecidableEq, Repr

inductive Config
  | wire (n : Word) (c : Wire)
  | square (n : Word) (c : Mul)
  | sum (n : Word) (c : Pair)
  | literal (p : Before) (c : SpanWordTransformMachine.Config)
  | core (p : Before) (c : Pair)
  | pad (p : During) (c : Pair)
  | key (p : After) (c : Key)
  | done (p : After) (k : Result)
deriving DecidableEq, Repr

abbrev Control := SqrtSquareWireMachine.Phase ⊕ ((MultiplicationMachine.Phase × AdditionMachine.Control) ⊕
  (RecipeBinaryPairArithmetic.Control ⊕ (SpanWordTransformMachine.Phase ⊕
  (RecipeBinaryPairArithmetic.Control ⊕ (RecipeBinaryPairArithmetic.Control ⊕
  (CapArithmeticMachine.Control ⊕ Unit))))))

def control : Config → Control
  | .wire _ c => .inl c.pc
  | .square _ c => .inr (.inl (c.pc,c.sub.pc))
  | .sum _ c => .inr (.inr (.inl (RecipeBinaryPairArithmetic.control c)))
  | .literal _ c => .inr (.inr (.inr (.inl c.pc)))
  | .core _ c => .inr (.inr (.inr (.inr (.inl (RecipeBinaryPairArithmetic.control c)))))
  | .pad _ c => .inr (.inr (.inr (.inr (.inr (.inl (RecipeBinaryPairArithmetic.control c))))))
  | .key _ c => .inr (.inr (.inr (.inr (.inr (.inr (.inl (CapArithmeticMachine.control c)))))))
  | .done _ _ => .inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))

def step : Config → Config
  | .wire n ⟨.done,r,[],rev⟩ => .square n (MultiplicationMachine.start rev r)
  | .wire n c => .wire n (SqrtSquareWireMachine.step c)
  | .square n ⟨.done,[],r,s,[],[],⟨.done,[],[],[]⟩⟩ =>
    .sum n (RecipeBinaryPairArithmetic.start .plus s r)
  | .square n c => .square n (MultiplicationMachine.step c)
  | .sum n (.done r) => .literal ⟨n,r.literal,r.source⟩
      (SpanWordTransformMachine.start (.literal 3) r.out)
  | .sum n c => .sum n (RecipeBinaryPairArithmetic.step c)
  | .literal p ⟨.done,l,[],[],a⟩ => .core p (RecipeBinaryPairArithmetic.start .plus l a)
  | .literal p c => .literal p (SpanWordTransformMachine.step c)
  | .core p (.done r) => .pad ⟨p.order,p.square,r.source,r.literal⟩
      (RecipeBinaryPairArithmetic.start .minus p.size r.out)
  | .core p c => .core p (RecipeBinaryPairArithmetic.step c)
  | .pad p (.done r) => .key ⟨p.square,p.subtotal,p.three,r⟩ (CapArithmeticMachine.start .minus1 p.order)
  | .pad p c => .pad p (RecipeBinaryPairArithmetic.step c)
  | .key p (.done k) => .done p k
  | .key p c => .key p (CapArithmeticMachine.step c)
  | q => q

def start (n r : Word) : Config := .wire n (SqrtSquareWireMachine.start r)

def result : Config → Option (Word × Word × Word)
  | .done p k => some (k.out,p.padding.out,p.square)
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

theorem wire_lift (a : Word) (n : ℕ) (q z : Wire)
    (h : SqrtSquareWireMachine.run n q=z) : Within n (.wire a q) (.wire a z) := by
  let stop : Wire → Prop := fun c => ∃ t rev, c=⟨.done,t,[],rev⟩
  refine lift (.wire a) SqrtSquareWireMachine.run SqrtSquareWireMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · rintro c ⟨t,rev,rfl⟩;rfl
  · intro c hc
    rcases c with ⟨pc,t,s,v⟩
    cases pc <;> try rfl
    cases s <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem square_lift (a : Word) (n : ℕ) (q z : Mul)
    (h : MultiplicationMachine.run n q=z) : Within n (.square a q) (.square a z) := by
  let stop : Mul → Prop := fun c => ∃ a y, c=⟨.done,[],a,y,[],[],MultiplicationMachine.cleanInner⟩
  refine lift (.square a) MultiplicationMachine.run MultiplicationMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · rintro c ⟨a,y,rfl⟩;rfl
  · intro c hc
    rcases c with ⟨pc,rem,a,y,u,v,⟨sp,i,acc,out⟩⟩
    cases pc <;> try rfl
    cases rem <;> cases u <;> cases v <;> try rfl
    cases sp <;> try rfl
    cases i <;> cases acc <;> cases out <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem pair_lift (f : Pair → Config) (d : ∀ q, (∀ r, q≠.done r) →
    step (f q)=f (RecipeBinaryPairArithmetic.step q))
    (n : ℕ) (q z : Pair) (h : RecipeBinaryPairArithmetic.Within n q z) :
    Within n (f q) (f z) := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨i,hi,e⟩ := lift f RecipeBinaryPairArithmetic.run RecipeBinaryPairArithmetic.step
    (fun c => ∃ r, c=.done r) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨r,rfl⟩; rfl)
    (fun q hq => d q (fun r he => hq ⟨r,he⟩)) k q z he
  exact ⟨i,hi.trans hk,e⟩

theorem literal_lift (p : Before) (k : ℕ) (q z : SpanWordTransformMachine.Config)
    (h : SpanWordTransformMachine.run k q=z) : Within k (.literal p q) (.literal p z) := by
  refine lift (.literal p) SpanWordTransformMachine.run SpanWordTransformMachine.step
    (fun c => ∃ t a, c=⟨.done,t,[],[],a⟩) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨t,a,rfl⟩;rfl
  · intro c hc
    rcases c with ⟨pc,t,s,v,a⟩
    cases pc <;> try rfl
    cases s <;> cases v <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem key_lift (p : After) (n : ℕ) (q z : Key) (h : CapArithmeticMachine.Within n q z) :
    Within n (.key p q) (.key p z) := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨i,hi,e⟩ := lift (.key p) CapArithmeticMachine.run CapArithmeticMachine.step
    (fun c => ∃ r, c=.done r) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨r,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) k q z he
  exact ⟨i,hi.trans hk,e⟩

def price (w : ℕ) := 20*w^2+130*w+65

theorem physical_shape {w N r : ℕ} (hN : N<2^w) (hf : r*r+r+3≤N) :
    let p := N-(r*r+r+3)
    Within (price w) (start (bits w N) (bits w r))
      (.done ⟨bits w (r*r),bits w (r*r+r),bits w 3,
        ⟨bits w N,bits w (r*r+r+3),bits w p,[],bits w p⟩⟩
        ⟨bits w r,bits w 1,bits w (if r<1 then r else r-1),[],bits w (r-1)⟩) := by
  let n := bits w N
  let rv := bits w r
  let square := bits w (r*r)
  let sum := bits w (r*r+r)
  let three := bits w 3
  let core := bits w (r*r+r+3)
  let pv := bits w (N-(r*r+r+3))
  let f : Before := ⟨n,rv,square⟩
  let g : During := ⟨rv,square,sum,three⟩
  let p : After := ⟨square,sum,three,⟨n,core,pv,[],pv⟩⟩
  have hr : r<2^w := by omega
  have hrs : r*r<2^w := by omega
  have hsum : r*r+r<2^w := by omega
  have hcore := hf.trans_lt hN
  have h1 : 1<2^w := by omega
  have hw := SqrtSquareWireMachine.physical_square_wires rv
  simp only [rv,bits_length] at hw
  have H0 := wire_lift n _ _ _ hw
  have e0 : step (.wire n ⟨.done,rv,[],rv.reverse⟩)=.square n (MultiplicationMachine.start rv.reverse rv) := rfl
  have H1 := square_lift n _ _ _ (MultiplicationMachine.mulW_input_value w r r hr hr hrs)
  have e1 : step (.square n ⟨.done,[],rv,square,[],[],MultiplicationMachine.cleanInner⟩)=
    .sum n (RecipeBinaryPairArithmetic.start .plus square rv) := rfl
  have H2 := pair_lift (.sum n) (by intro q h; cases q <;> first | rfl | exact False.elim (h _ rfl))
    _ _ _ (RecipeBinaryPairArithmetic.physical_plus hsum)
  have e2 : step (.sum n (.done ⟨square,rv,[],[],sum⟩))=.literal f (SpanWordTransformMachine.start (.literal 3) sum) := rfl
  have hL := SpanWordTransformMachine.literal_input 3 sum
  simp only [sum,bits_length] at hL
  have H3 := literal_lift f _ _ _ hL
  have e3 : step (.literal f ⟨.done,sum,[],[],three⟩)=.core f (RecipeBinaryPairArithmetic.start .plus sum three) := rfl
  have H4 := pair_lift (.core f) (by intro q h; cases q <;> first | rfl | exact False.elim (h _ rfl))
    _ _ _ (RecipeBinaryPairArithmetic.physical_plus hcore)
  have e4 : step (.core f (.done ⟨sum,three,[],[],core⟩))=.pad g (RecipeBinaryPairArithmetic.start .minus n core) := rfl
  have hP := RecipeBinaryPairArithmetic.physical_minus hN hcore
  simp only [show ¬N<r*r+r+3 from Nat.not_lt_of_ge hf,ite_false] at hP
  have H5 := pair_lift (.pad g) (by intro q h; cases q <;> first | rfl | exact False.elim (h _ rfl))
    _ _ _ hP
  have e5 : step (.pad g (.done ⟨n,core,pv,[],pv⟩))=.key p (CapArithmeticMachine.start .minus1 rv) := rfl
  have H6 := key_lift p _ _ _ (CapArithmeticMachine.physical_minus false hr h1)
  have e6 : step (.key p (.done ⟨rv,bits w 1,bits w (if r<1 then r else r-1),[],bits w (r-1)⟩))=
    .done p ⟨rv,bits w 1,bits w (if r<1 then r else r-1),[],bits w (r-1)⟩ := rfl
  have H := join (join (join (join (join (join (join (join (join (join (join (join (join H0 (one e0))
    H1) (one e1)) H2) (one e2)) H3) (one e3)) H4) (one e4)) H5) (one e5)) H6) (one e6)
  simp only [SqrtSquareWireMachine.price,MultiplicationMachine.sameWidth_price,SpanWordTransformMachine.price] at H
  have ht : 5*w+2+1+(20*w^2+17*w+3)+1+(19*w+9)+1+(7*w+3)+1+(19*w+9)+1+(28*w+14)+1+
    (35*w+18)+1=price w := by unfold price; omega
  rw [ht] at H
  exact H

theorem physical_bodyShapeRun {w N r : ℕ} (hN : N<2^w) (hf : r*r+r+3≤N) :
    ∃ k≤price w,
      result (run k (start (bits w N) (bits w r)))=
        some (bits w (bodyShapeRun w N r).1.1,bits w (bodyShapeRun w N r).1.2.1,
          bits w (bodyShapeRun w N r).1.2.2) := by
  obtain ⟨k,hk,he⟩ := physical_shape hN hf
  exact ⟨k,hk,by rw [he,bodyShapeRun_spec hN hf]; rfl⟩

end Patience.Orders.Query.RecipeSquareShapeMachine
