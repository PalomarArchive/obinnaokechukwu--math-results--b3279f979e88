module
public import Patience.OrdersRecipeTourTermScoreMachine

/-! # Paid copy of an exact encoded original action
Finite tags can be held in a control register; variable-sized coordinate words
are physically copied to separate banks. Output contains two independently
owned labels in the same bit order, one for trace and one for scoring. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeActionCopyMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Action := RecipeLabelMachine.Encoded
abbrev Lit := SpanWordTransformMachine.Config

inductive One | pin | pad
deriving DecidableEq, Repr, Fintype

def makeOne : One → Word → Action
  | .pin => .pin
  | .pad => .pad

inductive Config
  | route (x : Action)
  | unary (m : One) (c : Lit)
  | gridRow (g : Word) (c : Lit)
  | gridGroup (u u' : Word) (c : Lit)
  | done (original copy : Action)
deriving DecidableEq, Repr

abbrev Control := Fin 6 ⊕ ((Fin 4 × SpanWordTransformMachine.Phase) ⊕ Unit)

def control : Config → Control
  | .route x => .inl (RecipeTourTraceMachine.actionTag x)
  | .unary .pin c => .inr (.inl (0,c.pc))
  | .unary .pad c => .inr (.inl (1,c.pc))
  | .gridRow _ c => .inr (.inl (2,c.pc))
  | .gridGroup _ _ c => .inr (.inl (3,c.pc))
  | .done .. => .inr (.inr ())

def copy (x : Word) : Lit := SpanWordTransformMachine.start (.mask true) x

def step : Config → Config
  | .route .outside => .done .outside .outside
  | .route .left => .done .left .left
  | .route .right => .done .right .right
  | .route (.pin g) => .unary .pin (copy g)
  | .route (.pad g) => .unary .pad (copy g)
  | .route (.grid u g) => .gridRow g (copy u)
  | .unary m ⟨.done,x,[],[],y⟩ => .done (makeOne m x) (makeOne m y)
  | .unary m c => .unary m (SpanWordTransformMachine.step c)
  | .gridRow g ⟨.done,x,[],[],y⟩ => .gridGroup x y (copy g)
  | .gridRow g c => .gridRow g (SpanWordTransformMachine.step c)
  | .gridGroup u v ⟨.done,x,[],[],y⟩ => .done (.grid u x) (.grid v y)
  | .gridGroup u v c => .gridGroup u v (SpanWordTransformMachine.step c)
  | q => q

def start := Config.route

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

theorem copy_lift (f : Lit → Config)
    (drive : ∀ c, (¬∃ t a, c=⟨.done,t,[],[],a⟩) → step (f c)=f (SpanWordTransformMachine.step c))
    {n : ℕ} {x z : Lit} (h : SpanWordTransformMachine.run n x=z) : Within n (f x) (f z) :=
  lift f SpanWordTransformMachine.run SpanWordTransformMachine.step
    (fun c => ∃ t a, c=⟨.done,t,[],[],a⟩) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨t,a,rfl⟩;rfl) drive n x z h

def price (w : ℕ) : ℕ := 14*w+9

theorem physical_unary (w g : ℕ) (m : One) :
    Within (price w-1) (.unary m (copy (bits w g)))
      (.done (makeOne m (bits w g)) (makeOne m (bits w g))) := by
  let z := bits w g
  have l := SpanWordTransformMachine.mask_input true z
  simp only [z,bits_length,ite_true] at l
  have H := copy_lift (.unary m) (by
    intro c hc; rcases c with ⟨p,a,b,o,z⟩; cases p <;> try rfl
    cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) l
  have E : step (.unary m ⟨.done,z,[],[],z⟩)=.done (makeOne m z) (makeOne m z) := rfl
  exact widen (by unfold price SpanWordTransformMachine.price;omega) (join H (one E))

theorem physical_grid (w u g : ℕ) :
    Within (price w-1) (.gridRow (bits w g) (copy (bits w u)))
      (.done (.grid (bits w u) (bits w g)) (.grid (bits w u) (bits w g))) := by
  let x := bits w u
  let y := bits w g
  have l := SpanWordTransformMachine.mask_input true x
  have m := SpanWordTransformMachine.mask_input true y
  simp only [x,y,bits_length,ite_true] at l m
  have H0 := copy_lift (.gridRow y) (by
    intro c hc; rcases c with ⟨p,a,b,o,z⟩; cases p <;> try rfl
    cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) l
  have E0 : step (.gridRow y ⟨.done,x,[],[],x⟩)=.gridGroup x x (copy y) := rfl
  have H1 := copy_lift (.gridGroup x x) (by
    intro c hc; rcases c with ⟨p,a,b,o,z⟩; cases p <;> try rfl
    cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) m
  have E1 : step (.gridGroup x x ⟨.done,y,[],[],y⟩)=.done (.grid x y) (.grid x y) := rfl
  exact widen (by unfold price SpanWordTransformMachine.price;omega)
    (join (join (join H0 (one E0)) H1) (one E1))

theorem physical_copy (w : ℕ) (x : RawAction) :
    let y := RecipeLabelMachine.encode w x
    Within (price w) (start y) (.done y y) := by
  have h : 1+(price w-1)≤price w := by unfold price;omega
  cases x <;> try exact widen (by unfold price;omega) (one rfl)
  · exact widen h (join (one rfl) (physical_grid w _ _))
  · exact widen h (join (one rfl) (physical_unary w _ .pin))
  · exact widen h (join (one rfl) (physical_unary w _ .pad))

end Patience.Orders.Query.RecipeActionCopyMachine
