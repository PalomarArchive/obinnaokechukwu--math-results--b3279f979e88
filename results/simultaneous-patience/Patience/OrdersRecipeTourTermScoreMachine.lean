module
public import Patience.OrdersRecipeTourBodyScoreMachine

/-! # Exact physical source termRun from the owned labels and answers
A finite answer decoder chooses the head and relevant pair from the fixed
receipt slots. The actual body classifier runs, then writes its body word
and performs actual saturated minusW only if the original complement branch
requires it. All previously spent input tapes and residues can remain parked. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourTermScoreMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Action := RecipeLabelMachine.Encoded
abbrev Spent := RecipePreparedReadController.Spent
abbrev Body := RecipeTourBodyScoreMachine.Config
abbrev Frame := RecipeTourBodyScoreMachine.Frame
abbrev Kind := RecipeTourBodyScoreMachine.Kind
abbrev Response := RecipeTourBodyScoreMachine.Response
abbrev Lit := SpanWordTransformMachine.Config
abbrev Minus := RecipeBinaryPairArithmetic.Config

def headBit : Spent → Bool
  | .nil => false
  | .once a | .twice a _ | .thrice a _ _ => a.bit

def response (x : Action) (s : Spent) : Response :=
  ⟨headBit s,match x,s with
    | .grid ..,.thrice _ a b => some (a.bit,b.bit)
    | .grid ..,_ => none
    | _,.twice a b | _,.thrice a b _ => some (a.bit,b.bit)
    | _,_ => none⟩

def row : Action → Bool → Bool
  | .outside,_ | .pad _,_ => false
  | .grid ..,b => !b
  | _,_ => true

def column : Action → Bool
  | .outside | .pin _ | .pad _ => false
  | _ => true

def transform : Kind → SpanWordTransformMachine.Mode
  | .zero => .literal 0 | .one => .literal 1 | .quantum => .mask true

inductive Core
  | route (q : Word) (x y : Action)
  | body (q : Word) (flip : Bool) (b : Body)
  | emit (f : Frame) (flip : Bool) (c : Lit)
  | subtract (f : Frame) (c : Minus)
  | keep (f : Frame) (q out : Word)
  | done (f : Frame) (r : RecipeBinaryPairArithmetic.Result)
deriving DecidableEq, Repr

structure Config where
  receipts : Spent
  core : Core
deriving DecidableEq, Repr

abbrev Control := ((Fin 6 × Fin 6 × Bool × Option (Bool × Bool)) ⊕
  ((Bool × RecipeTourBodyScoreMachine.Control) ⊕
  ((Bool × SpanWordTransformMachine.Phase) ⊕ (RecipeBinaryPairArithmetic.Control ⊕ Bool))))

def control (c : Config) : Control :=
  match c.core with
  | .route _ x y =>
    let a := response x c.receipts
    .inl (RecipeTourTraceMachine.actionTag x,RecipeTourTraceMachine.actionTag y,a.head,a.pair)
  | .body _ f b => .inr (.inl (f,RecipeTourBodyScoreMachine.control b))
  | .emit _ f c => .inr (.inr (.inl (f,c.pc)))
  | .subtract _ c => .inr (.inr (.inr (.inl (RecipeBinaryPairArithmetic.control c))))
  | .keep .. => .inr (.inr (.inr (.inr false)))
  | .done .. => .inr (.inr (.inr (.inr true)))

def coreStep (s : Spent) : Core → Core
  | .route q x y =>
    let a := response x s
    .body q (row x a.head != column y) (RecipeTourBodyScoreMachine.start x y a)
  | .body q f (.done p k) => .emit p f (SpanWordTransformMachine.start (transform k) q)
  | .body q f c => .body q f (RecipeTourBodyScoreMachine.step c)
  | .emit p true ⟨.done,q,[],[],v⟩ => .subtract p (RecipeBinaryPairArithmetic.start .minus q v)
  | .emit p false ⟨.done,q,[],[],v⟩ => .keep p q v
  | .emit p f c => .emit p f (SpanWordTransformMachine.step c)
  | .subtract p (.done r) => .done p r
  | .subtract p c => .subtract p (RecipeBinaryPairArithmetic.step c)
  | q => q

def step (c : Config) : Config := {c with core := coreStep c.receipts c.core}

def start (q : Word) (x y : Action) (s : Spent) : Config := ⟨s,.route q x y⟩

def result (c : Config) : Option Word :=
  match c.core with
  | .keep _ _ x => some x
  | .done _ r => some r.out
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

theorem widen {n m : ℕ} {a z : Config} (hn : n≤m) (h : Within n a z) : Within m a z := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk.trans hn,he⟩

theorem body_lift (s : Spent) (q : Word) (f : Bool) {n : ℕ} {a z : Body}
    (h : RecipeTourBodyScoreMachine.Within n a z) :
    Within n ⟨s,.body q f a⟩ ⟨s,.body q f z⟩ := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (fun c => ⟨s,.body q f c⟩) RecipeTourBodyScoreMachine.run RecipeTourBodyScoreMachine.step
    (fun c => ∃ p z, c=.done p z) (fun _ => rfl) (fun _ _ => rfl) (by rintro c ⟨p,z,rfl⟩;rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) k a z he)

theorem emit_lift (s : Spent) (p : Frame) (f : Bool) {n : ℕ} {a z : Lit}
    (h : SpanWordTransformMachine.run n a=z) : Within n ⟨s,.emit p f a⟩ ⟨s,.emit p f z⟩ :=
  lift (fun c => ⟨s,.emit p f c⟩) SpanWordTransformMachine.run SpanWordTransformMachine.step
    (fun c => ∃ t a, c=⟨.done,t,[],[],a⟩) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨t,a,rfl⟩;rfl)
    (by intro c hc; rcases c with ⟨p,a,b,o,z⟩
        cases f <;> cases p <;> try rfl
        all_goals cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) n a z h

theorem minus_lift (s : Spent) (p : Frame) {n : ℕ} {a z : Minus}
    (h : RecipeBinaryPairArithmetic.Within n a z) :
    Within n ⟨s,.subtract p a⟩ ⟨s,.subtract p z⟩ := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (fun c => ⟨s,.subtract p c⟩) RecipeBinaryPairArithmetic.run RecipeBinaryPairArithmetic.step
    (fun c => ∃ z, c=.done z) (fun _ => rfl) (fun _ _ => rfl) (by rintro c ⟨z,rfl⟩;rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) k a z he)

theorem literal_exact (w q : ℕ) (k : Kind) :
    SpanWordTransformMachine.run (SpanWordTransformMachine.price w)
      (SpanWordTransformMachine.start (transform k) (bits w q))=
    ⟨.done,bits w q,[],[],bits w (k.value q)⟩ := by
  cases k
  · have h := SpanWordTransformMachine.literal_input 0 (bits w q)
    simp only [bits_length] at h
    exact h
  · have h := SpanWordTransformMachine.literal_input 1 (bits w q)
    simp only [bits_length] at h
    exact h
  · simpa only [transform,RecipeTourBodyScoreMachine.Kind.value,bits_length,ite_true] using
      SpanWordTransformMachine.mask_input true (bits w q)

theorem shape_emit {w q : ℕ} (s : Spent) (p : Frame) (f : Bool) (k : Kind)
    (hq : q<2^w) (h1 : 1<2^w) :
    ∃ z, Within (35*w+19) ⟨s,.emit p f (SpanWordTransformMachine.start (transform k) (bits w q))⟩ z ∧
      result z=some (bits w (if f then q-k.value q else k.value q)) := by
  let x := bits w q
  let y := bits w (k.value q)
  have H := emit_lift s p f (literal_exact w q k)
  cases f
  · have E : step ⟨s,.emit p false ⟨.done,x,[],[],y⟩⟩=⟨s,.keep p x y⟩ := rfl
    exact ⟨_,widen (by unfold SpanWordTransformMachine.price;omega) (join H (one E)),rfl⟩
  · have E : step ⟨s,.emit p true ⟨.done,x,[],[],y⟩⟩=
        ⟨s,.subtract p (RecipeBinaryPairArithmetic.start .minus x y)⟩ := rfl
    have h : k.value q<2^w := by cases k <;> simp [RecipeTourBodyScoreMachine.Kind.value,hq,h1]
    have P := minus_lift s p (RecipeBinaryPairArithmetic.physical_minus hq h)
    let r : RecipeBinaryPairArithmetic.Result := ⟨x,y,bits w (if q < k.value q then q else q-k.value q),[],bits w (q-k.value q)⟩
    have E' : step ⟨s,.subtract p (.done r)⟩=⟨s,.done p r⟩ := rfl
    exact ⟨_,widen (by unfold SpanWordTransformMachine.price;omega)
      (join (join (join H (one E)) P) (one E')),rfl⟩

theorem response_spec (w : ℕ) (x : RawAction) (s : Spent) :
    response (RecipeLabelMachine.encode w x) s=RecipeTourBodyScoreMachine.ofSource
      (s.bits.headD false) (responseTail x s.bits) := by
  cases x <;> cases s <;> rfl

theorem row_spec (w : ℕ) (x : RawAction) (b : Bool) :
    row (RecipeLabelMachine.encode w x) b=rowBit x b := by cases x <;> rfl

theorem column_spec (w : ℕ) (x : RawAction) :
    column (RecipeLabelMachine.encode w x)=columnBit x := by cases x <;> rfl

def price (w : ℕ) : ℕ := RecipeTourBodyScoreMachine.price w+35*w+21

theorem physical_termRun {w q : ℕ} (x y : RawAction) (s : Spent)
    (hq : q<2^w) (h1 : 1<2^w)
    (hx : RecipeTourBodyScoreMachine.fits w x) (hy : RecipeTourBodyScoreMachine.fits w y) :
    ∃ z, Within (price w) (start (bits w q) (RecipeLabelMachine.encode w x)
      (RecipeLabelMachine.encode w y) s) z ∧ result z=some (bits w (termRun w q x y s.bits).1) := by
  let a := response (RecipeLabelMachine.encode w x) s
  let X := RecipeLabelMachine.encode w x
  let Y := RecipeLabelMachine.encode w y
  let f := row X a.head != column Y
  let k := RecipeTourBodyScoreMachine.sourceKind w x y a
  have E0 : step (start (bits w q) X Y s)=
      ⟨s,.body (bits w q) f (RecipeTourBodyScoreMachine.start X Y a)⟩ := rfl
  obtain ⟨b,hb,eb⟩ := RecipeTourBodyScoreMachine.physical_body x y hx hy a
  have H0 := body_lift s (bits w q) f hb
  cases b <;> simp [RecipeTourBodyScoreMachine.result] at eb
  rename_i p v
  subst v
  have E1 : step ⟨s,.body (bits w q) f (.done p k)⟩=
    ⟨s,.emit p f (SpanWordTransformMachine.start (transform k) (bits w q))⟩ := rfl
  obtain ⟨z,hz,ez⟩ := shape_emit s p f k hq h1
  refine ⟨z,widen (by unfold price;omega) (join (join (join (one E0) H0) (one E1)) hz),?_⟩
  apply ez.trans
  have hval : k.value q=(bodyRun w q x y (s.bits.headD false) (responseTail x s.bits)).1 := by
    unfold k a
    rw [response_spec]
    exact RecipeTourBodyScoreMachine.bodyEq w q x y _ _
  have hfit : k.value q<2^w := by cases k <;> simp [RecipeTourBodyScoreMachine.Kind.value,hq,h1]
  have hbit : a.head=s.bits.headD false := by unfold a; rw [response_spec]; rfl
  unfold termRun
  simp only [←hval,minusW_spec hq hfit]
  unfold f X Y
  rw [row_spec,column_spec,hbit]
  cases (rowBit x (s.bits.headD false)) <;> cases columnBit y <;> rfl

end Patience.Orders.Query.RecipeTourTermScoreMachine
