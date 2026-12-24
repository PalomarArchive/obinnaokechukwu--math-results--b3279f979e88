module
public import Patience.OrdersRecipeTourColumnMachine

/-! # Physical source firstRun
Form literal one, run the original full equality comparison on actual words,
then physically emit the selected constant at the original width. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourFirstMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Lit := SpanWordTransformMachine.Config
abbrev Eq := RecipeTourEqualityMachine.Config

inductive Config
  | literal (c : Lit)
  | compare (c : Eq)
  | emit (f : RecipeTourEqualityMachine.Output) (c : Lit)
  | done (f : RecipeTourEqualityMachine.Output) (out : Word)
deriving DecidableEq, Repr

abbrev Control := SpanWordTransformMachine.Phase ⊕
  (RecipeTourEqualityMachine.Control ⊕ (SpanWordTransformMachine.Phase ⊕ Unit))

def control : Config → Control
  | .literal c => .inl c.pc
  | .compare c => .inr (.inl (RecipeTourEqualityMachine.control c))
  | .emit _ c => .inr (.inr (.inl c.pc))
  | .done .. => .inr (.inr (.inr ()))

def step : Config → Config
  | .literal ⟨.done,x,[],[],o⟩ => .compare (RecipeTourEqualityMachine.start x o)
  | .literal c => .literal (SpanWordTransformMachine.step c)
  | .compare (.done f) =>
    .emit {f with left := []} (SpanWordTransformMachine.start (.literal (if f.equal then 2 else 1)) f.left)
  | .compare c => .compare (RecipeTourEqualityMachine.step c)
  | .emit f ⟨.done,x,[],[],a⟩ => .done {f with left := x} a
  | .emit f c => .emit f (SpanWordTransformMachine.step c)
  | q => q

def start (g : Word) : Config := .literal (SpanWordTransformMachine.start (.literal 1) g)

def result : Config → Option Word
  | .done _ a => some a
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

theorem literal_lift (f : Lit → Config)
    (drive : ∀ c, (¬∃ t a, c=⟨.done,t,[],[],a⟩) → step (f c)=f (SpanWordTransformMachine.step c))
    {n : ℕ} {x z : Lit} (h : SpanWordTransformMachine.run n x=z) : Within n (f x) (f z) :=
  lift f SpanWordTransformMachine.run SpanWordTransformMachine.step
    (fun c => ∃ t a, c=⟨.done,t,[],[],a⟩) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨t,a,rfl⟩;rfl) drive n x z h

theorem eq_lift {n : ℕ} {x z : Eq} (h : RecipeTourEqualityMachine.Within n x z) :
    Within n (.compare x) (.compare z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift .compare RecipeTourEqualityMachine.run RecipeTourEqualityMachine.step
    (fun c => ∃ z, c=.done z) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨z,rfl⟩;rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) k x z he)

def price (w : ℕ) : ℕ := 56*w+31

theorem physical_first {w g : ℕ} (hg : g<2^w) (h1 : 1<2^w) :
    ∃ z, Within (price w) (start (bits w g)) z ∧ result z=some (bits w (firstRun w g).1) := by
  let x := bits w g
  let o := bits w 1
  let a := conditional w g 1
  let b := conditional w 1 g
  let ok := (eqRun w g 1).1
  let t : Fin 32 := if ok then 2 else 1
  let f : RecipeTourEqualityMachine.Output := ⟨x,o,bits w a.1.1,bits w b.1.1,ok⟩
  let f' : RecipeTourEqualityMachine.Output := {f with left := []}
  have l := SpanWordTransformMachine.literal_input 1 x
  simp only [x,bits_length] at l
  have H0 := literal_lift .literal (by
    intro c hc; rcases c with ⟨p,a,b,o,z⟩
    cases p <;> try rfl
    cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) l
  have E0 : step (.literal ⟨.done,x,[],[],o⟩)=.compare (RecipeTourEqualityMachine.start x o) := rfl
  have H1 := eq_lift (RecipeTourEqualityMachine.physical_equality hg h1)
  have E1 : step (.compare (.done f))=.emit f' (SpanWordTransformMachine.start (.literal t) x) := rfl
  have l' := SpanWordTransformMachine.literal_input t x
  simp only [x,bits_length] at l'
  have H2 := literal_lift (.emit f') (by
    intro c hc; rcases c with ⟨p,a,b,o,z⟩
    cases p <;> try rfl
    cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) l'
  have E2 : step (.emit f' ⟨.done,x,[],[],bits w t.val⟩)=.done {f' with left := x} (bits w t.val) := rfl
  refine ⟨_,widen (by unfold price SpanWordTransformMachine.price RecipeTourEqualityMachine.price;omega)
    (join (join (join (join (join H0 (one E0)) H1) (one E1)) H2) (one E2)),?_⟩
  change some (bits w t.val)=some (bits w (if ok then 2 else 1))
  by_cases h : ok <;> simp [t,h]

end Patience.Orders.Query.RecipeTourFirstMachine
