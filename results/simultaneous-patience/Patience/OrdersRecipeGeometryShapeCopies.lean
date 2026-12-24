module
public import Patience.OrdersRecipePreparedTypedGame

/-! # Physical copies of source shape for both numbered action calls
Order is needed by each decoder and the later game; square and padding by
each decoder. The actual preserving bit-stack transform creates seven
independently owned output words from the three original shape words. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGeometryShapeCopies

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Shape := RecipeLabelMachine.Shape
abbrev Lit := SpanWordTransformMachine.Config

structure OrderBanks where
  game : Word
  row : Word
  col : Word
deriving DecidableEq, Repr

structure Squares where
  row : Word
  col : Word
deriving DecidableEq, Repr

inductive Config
  | order1 (rr p : Word) (c : Lit)
  | order2 (r rr p : Word) (c : Lit)
  | square (r : OrderBanks) (p : Word) (c : Lit)
  | padding (r : OrderBanks) (s : Squares) (c : Lit)
  | done (game : Word) (row col : Shape)
deriving DecidableEq, Repr

abbrev Control := (Fin 4 × SpanWordTransformMachine.Phase) ⊕ Unit

def control : Config → Control
  | .order1 _ _ c => .inl (0,c.pc)
  | .order2 _ _ _ c => .inl (1,c.pc)
  | .square _ _ c => .inl (2,c.pc)
  | .padding _ _ c => .inl (3,c.pc)
  | .done .. => .inr ()

def copy (x : Word) : Lit := SpanWordTransformMachine.start (.mask true) x

def step : Config → Config
  | .order1 rr p ⟨.done,r,[],[],s⟩ => .order2 r rr p (copy s)
  | .order1 rr p c => .order1 rr p (SpanWordTransformMachine.step c)
  | .order2 r rr p ⟨.done,s,[],[],t⟩ => .square ⟨r,s,t⟩ p (copy rr)
  | .order2 r rr p c => .order2 r rr p (SpanWordTransformMachine.step c)
  | .square r p ⟨.done,s,[],[],t⟩ => .padding r ⟨s,t⟩ (copy p)
  | .square r p c => .square r p (SpanWordTransformMachine.step c)
  | .padding r s ⟨.done,p,[],[],q⟩ => .done r.game ⟨r.row,s.row,p⟩ ⟨r.col,s.col,q⟩
  | .padding r s c => .padding r s (SpanWordTransformMachine.step c)
  | q => q

def start (s : Shape) : Config := .order1 s.square s.padding (copy s.order)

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

def price (u : ℕ) : ℕ := 28*u+16

theorem physical_shapeCopies (u r rr p : ℕ) :
    let s : Shape := ⟨bits u r,bits u rr,bits u p⟩
    Within (price u) (start s) (.done (bits u r) s s) := by
  let rs := bits u r
  let sq := bits u rr
  let ps := bits u p
  let orders : OrderBanks := ⟨rs,rs,rs⟩
  let squares : Squares := ⟨sq,sq⟩
  let s : Shape := ⟨rs,sq,ps⟩
  have hr := SpanWordTransformMachine.mask_input true rs
  have hrr := SpanWordTransformMachine.mask_input true sq
  have hp := SpanWordTransformMachine.mask_input true ps
  simp only [rs,sq,ps,bits_length,ite_true] at hr hrr hp
  have H0 := copy_lift (.order1 sq ps) (by
    intro c hc; rcases c with ⟨p,a,b,o,z⟩; cases p <;> try rfl
    cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) hr
  have E0 : step (.order1 sq ps ⟨.done,rs,[],[],rs⟩)=.order2 rs sq ps (copy rs) := rfl
  have H1 := copy_lift (.order2 rs sq ps) (by
    intro c hc; rcases c with ⟨p,a,b,o,z⟩; cases p <;> try rfl
    cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) hr
  have E1 : step (.order2 rs sq ps ⟨.done,rs,[],[],rs⟩)=.square orders ps (copy sq) := rfl
  have H2 := copy_lift (.square orders ps) (by
    intro c hc; rcases c with ⟨p,a,b,o,z⟩; cases p <;> try rfl
    cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) hrr
  have E2 : step (.square orders ps ⟨.done,sq,[],[],sq⟩)=.padding orders squares (copy ps) := rfl
  have H3 := copy_lift (.padding orders squares) (by
    intro c hc; rcases c with ⟨p,a,b,o,z⟩; cases p <;> try rfl
    cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) hp
  have E3 : step (.padding orders squares ⟨.done,ps,[],[],ps⟩)=.done rs s s := rfl
  exact widen (by unfold price SpanWordTransformMachine.price;omega)
    (join (join (join (join (join (join (join H0 (one E0)) H1) (one E1)) H2) (one E2)) H3) (one E3))

end Patience.Orders.Query.RecipeGeometryShapeCopies
