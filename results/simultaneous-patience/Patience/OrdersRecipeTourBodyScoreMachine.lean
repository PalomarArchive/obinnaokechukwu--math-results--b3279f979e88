module
public import Patience.OrdersRecipeTypedOracleTranscript

/-! # Actual source bodyRun scoring to one of three finite selectors
The numeric word q is not read during classification; exact existing equality
circuits are used for group, row, padding, and pin comparisons. Both true
and false responses consume the original finite source case without fabricating
a word. The subsequent original complement operation is separate. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourBodyScoreMachine

open Patience.Orders.Binary Patience.TourOracle
abbrev Word := List Bool
abbrev Action := RecipeLabelMachine.Encoded
abbrev EQ := RecipeTourEqualityMachine.Config
abbrev EO := RecipeTourEqualityMachine.Output
abbrev Lit := SpanWordTransformMachine.Config

inductive Kind | zero | one | quantum
deriving DecidableEq, Repr, Fintype

def Kind.value (q : ℕ) : Kind → ℕ
  | .zero => 0 | .one => 1 | .quantum => q

def asKind (b : Bool) : Kind := if b then .one else .zero

def different (v : Option (Bool × Bool)) : Kind :=
  match v with | some (x,y) => if x==y then .zero else .quantum | none => .zero

structure Response where
  head : Bool
  pair : Option (Bool × Bool)
deriving DecidableEq, Repr

def ofSource (head : Bool) (tail : List Bool) : Response :=
  ⟨head,match tail with | x::y::_ => some (x,y) | _ => none⟩

inductive Frame
  | raw (x y : Action)
  | groups (u v : Word) (e : EO)
  | rows (groups : EO) (rows : EO)
  | single (leftRow : Word) (e : EO)
  | pin (row group : EO)
deriving DecidableEq, Repr

inductive Config
  | route (x y : Action) (a : Response)
  | compareGroups (u v : Word) (a : Option (Bool × Bool)) (c : EQ)
  | compareRows (f : EO) (c : EQ)
  | compareSingle (leftRow : Word) (c : EQ)
  | literalZero (g h : Word) (c : Lit)
  | pinRow (g h : Word) (c : EQ)
  | pinGroup (f : EO) (c : EQ)
  | done (f : Frame) (o : Kind)
deriving DecidableEq, Repr

abbrev Control := (Fin 6 × Fin 6 × Bool × Option (Bool × Bool)) ⊕
  ((Fin 5 × RecipeTourEqualityMachine.Control × Bool × Option (Bool × Bool)) ⊕
  (SpanWordTransformMachine.Phase ⊕ Kind))

def control : Config → Control
  | .route x y a => .inl (RecipeTourTraceMachine.actionTag x,RecipeTourTraceMachine.actionTag y,a.head,a.pair)
  | .compareGroups _ _ a e => .inr (.inl (0,RecipeTourEqualityMachine.control e,false,a))
  | .compareRows _ e => .inr (.inl (1,RecipeTourEqualityMachine.control e,false,none))
  | .compareSingle _ e => .inr (.inl (2,RecipeTourEqualityMachine.control e,false,none))
  | .pinRow _ _ e => .inr (.inl (3,RecipeTourEqualityMachine.control e,false,none))
  | .pinGroup r e => .inr (.inl (4,RecipeTourEqualityMachine.control e,r.equal,none))
  | .literalZero _ _ c => .inr (.inr (.inl c.pc))
  | .done _ k => .inr (.inr (.inr k))

def start := Config.route

def route (x y : Action) (a : Response) : Config :=
  match x,y with
  | .left,.left | .left,.pin _ | .left,.pad _ | .right,.right | .pad _,.right =>
      .done (.raw x y) .one
  | .grid u g,.grid v h => .compareGroups u v a.pair (RecipeTourEqualityMachine.start g h)
  | .grid u g,.pin h => .compareSingle u (RecipeTourEqualityMachine.start g h)
  | .pad g,.pad h => .compareSingle [] (RecipeTourEqualityMachine.start g h)
  | .grid _ _,.right => .done (.raw x y) (asKind a.head)
  | .pin g,.grid v h => .literalZero g h (SpanWordTransformMachine.start (.literal 0) v)
  | _,_ => .done (.raw x y) .zero

def step : Config → Config
  | .route x y a => route x y a
  | .compareGroups u v a (.done g) =>
    if g.equal then .compareRows g (RecipeTourEqualityMachine.start u v)
    else .done (.groups u v g) (different a)
  | .compareGroups u v a c => .compareGroups u v a (RecipeTourEqualityMachine.step c)
  | .compareRows f (.done e) => .done (.rows f e) (asKind e.equal)
  | .compareRows f c => .compareRows f (RecipeTourEqualityMachine.step c)
  | .compareSingle u (.done e) => .done (.single u e) (asKind e.equal)
  | .compareSingle u c => .compareSingle u (RecipeTourEqualityMachine.step c)
  | .literalZero g h ⟨.done,v,[],[],z⟩ => .pinRow g h (RecipeTourEqualityMachine.start v z)
  | .literalZero g h c => .literalZero g h (SpanWordTransformMachine.step c)
  | .pinRow g h (.done e) => .pinGroup e (RecipeTourEqualityMachine.start h g)
  | .pinRow g h c => .pinRow g h (RecipeTourEqualityMachine.step c)
  | .pinGroup f (.done e) => .done (.pin f e) (asKind (f.equal && e.equal))
  | .pinGroup f c => .pinGroup f (RecipeTourEqualityMachine.step c)
  | q => q

def result : Config → Option Kind
  | .done _ k => some k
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

theorem eq_lift (f : EQ → Config)
    (drive : ∀ c, (¬∃ o, c=.done o) → step (f c)=f (RecipeTourEqualityMachine.step c))
    {n : ℕ} {a z : EQ} (h : RecipeTourEqualityMachine.Within n a z) : Within n (f a) (f z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift f RecipeTourEqualityMachine.run RecipeTourEqualityMachine.step
    (fun c => ∃ z, c=.done z) (fun _ => rfl) (fun _ _ => rfl) (by rintro c ⟨x,rfl⟩;rfl) drive k a z he)

theorem literal_lift (g h : Word) {n : ℕ} {a z : Lit} (he : SpanWordTransformMachine.run n a=z) :
    Within n (.literalZero g h a) (.literalZero g h z) :=
  lift (.literalZero g h) SpanWordTransformMachine.run SpanWordTransformMachine.step
    (fun c => ∃ t a, c=⟨.done,t,[],[],a⟩) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨t,a,rfl⟩;rfl)
    (by intro c hc; rcases c with ⟨p,a,b,o,z⟩
        cases p <;> try rfl
        cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) n a z he

def equality (w x y : ℕ) : EO :=
  ⟨bits w x,bits w y,bits w (conditional w x y).1.1,bits w (conditional w y x).1.1,(eqRun w x y).1⟩

def price (w : ℕ) : ℕ := 91*w+52

theorem physical_oneEq {w g h : ℕ} (u : Word) (hg : g<2^w) (hh : h<2^w) :
    ∃ z, Within (price w-1) (.compareSingle u (RecipeTourEqualityMachine.start (bits w g) (bits w h))) z ∧
      result z=some (asKind (eqRun w g h).1) := by
  have H := eq_lift (.compareSingle u)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩))
    (RecipeTourEqualityMachine.physical_equality hg hh)
  have E : step (.compareSingle u (.done (equality w g h)))=
      .done (.single u (equality w g h)) (asKind (eqRun w g h).1) := rfl
  exact ⟨_,widen (by unfold price RecipeTourEqualityMachine.price;omega) (join H (one E)),rfl⟩

theorem physical_grid {w u g v h : ℕ} (a : Option (Bool × Bool)) (hu : u<2^w) (hg : g<2^w)
    (hv : v<2^w) (hh : h<2^w) :
    ∃ z, Within (price w-1)
      (.compareGroups (bits w u) (bits w v) a (RecipeTourEqualityMachine.start (bits w g) (bits w h))) z ∧
      result z=some (if (eqRun w g h).1 then asKind (eqRun w u v).1 else different a) := by
  let us := bits w u
  let vs := bits w v
  let f := equality w g h
  have H := eq_lift (.compareGroups us vs a)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩))
    (RecipeTourEqualityMachine.physical_equality hg hh)
  by_cases he : (eqRun w g h).1
  · have E : step (.compareGroups us vs a (.done f))=
        .compareRows f (RecipeTourEqualityMachine.start us vs) := by simp [step,f,equality,he]
    have J := eq_lift (.compareRows f)
      (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩))
      (RecipeTourEqualityMachine.physical_equality hu hv)
    have F : step (.compareRows f (.done (equality w u v)))=
        .done (.rows f (equality w u v)) (asKind (eqRun w u v).1) := rfl
    refine ⟨_,widen (by unfold price RecipeTourEqualityMachine.price;omega)
      (join (join (join H (one E)) J) (one F)),?_⟩
    rw [ite_eq_left he]
    rfl
  · have E : step (.compareGroups us vs a (.done f))=.done (.groups us vs f) (different a) := by
      simp [step,f,equality,he]
    refine ⟨_,widen (by unfold price RecipeTourEqualityMachine.price;omega) (join H (one E)),?_⟩
    rw [ite_eq_right he]
    rfl

theorem physical_pin {w g v h : ℕ} (hg : g<2^w) (hv : v<2^w) (hh : h<2^w) :
    ∃ z, Within (price w-1)
      (.literalZero (bits w g) (bits w h) (SpanWordTransformMachine.start (.literal 0) (bits w v))) z ∧
      result z=some (asKind ((eqRun w v 0).1 && (eqRun w h g).1)) := by
  let gs := bits w g
  let vs := bits w v
  let hs := bits w h
  let zs := bits w 0
  have l := SpanWordTransformMachine.literal_input 0 vs
  simp only [vs,bits_length] at l
  have H0 := literal_lift gs hs l
  have E0 : step (.literalZero gs hs ⟨.done,vs,[],[],zs⟩)=.pinRow gs hs
      (RecipeTourEqualityMachine.start vs zs) := rfl
  have H1 := eq_lift (.pinRow gs hs)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩))
    (RecipeTourEqualityMachine.physical_equality hv (by positivity : 0<2^w))
  have E1 : step (.pinRow gs hs (.done (equality w v 0)))=.pinGroup (equality w v 0)
      (RecipeTourEqualityMachine.start hs gs) := rfl
  have H2 := eq_lift (.pinGroup (equality w v 0))
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩))
    (RecipeTourEqualityMachine.physical_equality hh hg)
  have E2 : step (.pinGroup (equality w v 0) (.done (equality w h g)))=
      .done (.pin (equality w v 0) (equality w h g)) (asKind ((eqRun w v 0).1 && (eqRun w h g).1)) := rfl
  exact ⟨_,widen (by unfold price SpanWordTransformMachine.price RecipeTourEqualityMachine.price;omega)
    (join (join (join (join (join H0 (one E0)) H1) (one E1)) H2) (one E2)),rfl⟩

def fits (w : ℕ) : RawAction → Prop
  | .grid u g => u<2^w ∧ g<2^w
  | .pin g | .pad g => g<2^w
  | _ => True

def sourceKind (w : ℕ) (x y : RawAction) (a : Response) : Kind :=
  match x,y with
  | .left,.left | .left,.pin _ | .left,.pad _ | .right,.right | .pad _,.right => .one
  | .grid u g,.grid v h => if (eqRun w g h).1 then asKind (eqRun w u v).1 else different a.pair
  | .grid _ g,.pin h | .pad g,.pad h => asKind (eqRun w g h).1
  | .grid _ _,.right => asKind a.head
  | .pin g,.grid v h => asKind ((eqRun w v 0).1 && (eqRun w h g).1)
  | _,_ => .zero

theorem bodyEq (w q : ℕ) (x y : RawAction) (head : Bool) (tail : List Bool) :
    (sourceKind w x y (ofSource head tail)).value q=(bodyRun w q x y head tail).1 := by
  have bit (b : Bool) : (asKind b).value q=bitNat b := by cases b <;> rfl
  cases x <;> cases y
  all_goals simp only [sourceKind,bodyRun,ofSource]
  all_goals try rfl
  all_goals try exact bit _
  split
  · exact bit _
  · rcases tail with _|⟨a,_|⟨b,bs⟩⟩
    all_goals try rfl
    change (different (some (a,b))).value q=if a==b then 0 else q
    cases a <;> cases b <;> rfl

theorem physical_body {w : ℕ} (x y : RawAction) (hx : fits w x) (hy : fits w y) (a : Response) :
    ∃ z, Within (price w) (start (RecipeLabelMachine.encode w x) (RecipeLabelMachine.encode w y) a) z ∧
      result z=some (sourceKind w x y a) := by
  have hb : 1+(price w-1)≤price w := by unfold price;omega
  cases x <;> cases y
  all_goals try exact ⟨_,widen (by unfold price;omega) (one rfl),rfl⟩
  · obtain ⟨z,hz,he⟩ := physical_grid a.pair hx.1 hx.2 hy.1 hy.2
    exact ⟨z,widen hb (join (one rfl) hz),he⟩
  · obtain ⟨z,hz,he⟩ := physical_oneEq (bits w _) hx.2 hy
    exact ⟨z,widen hb (join (one rfl) hz),he⟩
  · obtain ⟨z,hz,he⟩ := physical_pin hx hy.1 hy.2
    exact ⟨z,widen hb (join (one rfl) hz),he⟩
  · obtain ⟨z,hz,he⟩ := physical_oneEq [] hx hy
    exact ⟨z,widen hb (join (one rfl) hz),he⟩

end Patience.Orders.Query.RecipeTourBodyScoreMachine
