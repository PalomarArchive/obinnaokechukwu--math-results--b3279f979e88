module
public import Patience.OrdersRecipeTourEqualityMachine

/-! # Exact original wrapRun on stored words
Physically increment the input, run both equality comparisons against the order,
and construct literal zero only on the wrap branch. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourWrapMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Add := CapArithmeticMachine.Config
abbrev Eq := RecipeTourEqualityMachine.Config
abbrev Literal := SpanWordTransformMachine.Config

inductive Config
  | increment (r : Word) (c : Add)
  | compare (f : CapArithmeticMachine.Result) (c : Eq)
  | zero (f : CapArithmeticMachine.Result) (g : RecipeTourEqualityMachine.Output) (c : Literal)
  | keep (f : CapArithmeticMachine.Result) (g : RecipeTourEqualityMachine.Output)
  | done (f : CapArithmeticMachine.Result) (g : RecipeTourEqualityMachine.Output) (out : Word)
deriving DecidableEq, Repr

abbrev Control := CapArithmeticMachine.Control ⊕ (RecipeTourEqualityMachine.Control ⊕
  (SpanWordTransformMachine.Phase ⊕ Bool))

def control : Config → Control
  | .increment _ c => .inl (CapArithmeticMachine.control c)
  | .compare _ c => .inr (.inl (RecipeTourEqualityMachine.control c))
  | .zero _ _ c => .inr (.inr (.inl c.pc))
  | .keep .. => .inr (.inr (.inr false))
  | .done .. => .inr (.inr (.inr true))

def step : Config → Config
  | .increment r (.done d) =>
      .compare {d with out := []} (RecipeTourEqualityMachine.start d.out r)
  | .increment r c => .increment r (CapArithmeticMachine.step c)
  | .compare f (.done g) =>
    if g.equal then .zero f {g with left := []} (SpanWordTransformMachine.start (.literal 0) g.left)
    else .keep f g
  | .compare f c => .compare f (RecipeTourEqualityMachine.step c)
  | .zero f g ⟨.done,x,[],[],z⟩ => .done f {g with left := x} z
  | .zero f g c => .zero f g (SpanWordTransformMachine.step c)
  | q => q

def start (r v : Word) : Config := .increment r (CapArithmeticMachine.start .add1 v)

def result : Config → Option Word
  | .keep _ g => some g.left
  | .done _ _ z => some z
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

theorem add_lift (r : Word) {n : ℕ} {x z : Add}
    (h : CapArithmeticMachine.Within n x z) : Within n (.increment r x) (.increment r z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.increment r) CapArithmeticMachine.run CapArithmeticMachine.step
    (fun c => ∃ z, c=.done z) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨z,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) k x z he)

theorem eq_lift (f : CapArithmeticMachine.Result) {n : ℕ} {x z : Eq}
    (h : RecipeTourEqualityMachine.Within n x z) : Within n (.compare f x) (.compare f z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.compare f) RecipeTourEqualityMachine.run RecipeTourEqualityMachine.step
    (fun c => ∃ z, c=.done z) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨z,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) k x z he)

theorem literal_lift (f : CapArithmeticMachine.Result) (g : RecipeTourEqualityMachine.Output)
    {n : ℕ} {x z : Literal} (h : SpanWordTransformMachine.run n x=z) : Within n (.zero f g x) (.zero f g z) :=
  lift (.zero f g) SpanWordTransformMachine.run SpanWordTransformMachine.step
    (fun c => ∃ t a, c=⟨.done,t,[],[],a⟩) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨t,a,rfl⟩;rfl)
    (by intro c hc; rcases c with ⟨p,a,b,o,z⟩
        cases p <;> try rfl
        cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) n x z h

def price (w : ℕ) : ℕ := 75*w+41

theorem physical_wrap {w r v : ℕ} (hr : r<2^w) (hv : v+1<2^w) :
    ∃ z, Within (price w) (start (bits w r) (bits w v)) z ∧
      result z=some (bits w (wrapRun w r v).1) := by
  let rs := bits w r
  let v0 := bits w v
  let v1 := bits w (v+1)
  let f : CapArithmeticMachine.Result := ⟨v0,bits w 1,[],[],v1⟩
  let a := conditional w (v+1) r
  let b := conditional w r (v+1)
  let ok := (eqRun w (v+1) r).1
  let f' : CapArithmeticMachine.Result := {f with out := []}
  let g : RecipeTourEqualityMachine.Output := ⟨v1,rs,bits w a.1.1,bits w b.1.1,ok⟩
  have H0 := add_lift rs (CapArithmeticMachine.physical_add1 hv)
  have E0 : step (.increment rs (.done f))=.compare f' (RecipeTourEqualityMachine.start v1 rs) := rfl
  have H1 := join (join H0 (one E0)) (eq_lift f' (RecipeTourEqualityMachine.physical_equality hv hr))
  have hplus := plus_spec hv
  by_cases hc : ok
  · let g' : RecipeTourEqualityMachine.Output := {g with left := []}
    have E1 : step (.compare f' (.done g))=.zero f' g' (SpanWordTransformMachine.start (.literal 0) v1) := by
      simp [step,g,g',hc]
    have l := SpanWordTransformMachine.literal_input 0 v1
    simp only [v1,bits_length] at l
    have E2 : step (.zero f' g' ⟨.done,v1,[],[],bits w 0⟩)=
        .done f' {g' with left := v1} (bits w 0) := rfl
    refine ⟨_,widen (by unfold price RecipeTourEqualityMachine.price SpanWordTransformMachine.price;omega)
      (join (join (join H1 (one E1)) (literal_lift f' g' l)) (one E2)),?_⟩
    unfold wrapRun
    rw [hplus]
    change some (bits w 0)=some (bits w (if ok then 0 else v+1))
    rw [ite_eq_left hc]
  · have E1 : step (.compare f' (.done g))=.keep f' g := by simp [step,g,hc]
    refine ⟨_,widen (by unfold price RecipeTourEqualityMachine.price;omega) (join H1 (one E1)),?_⟩
    unfold wrapRun
    rw [hplus]
    change some v1=some (bits w (if ok then 0 else v+1))
    rw [ite_eq_right hc]

end Patience.Orders.Query.RecipeTourWrapMachine
