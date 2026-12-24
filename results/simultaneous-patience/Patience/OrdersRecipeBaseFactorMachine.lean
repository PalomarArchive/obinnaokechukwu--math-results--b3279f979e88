module
public import Patience.OrdersRecipeWorkspaceTapeMachine
public import Patience.OrdersRecipePowerMachine

/-! # Exact physical baseFactor leaf of the source stock expression
A unary level and a physically sized template are the inputs. The
machine produces the actual ternary exponent, emits 3, and uses
source power/increment/scale4. No raw base factor is supplied. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeBaseFactorMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit

structure Held where
  level : Tape
  rounds : Tape
  template : Word
deriving DecidableEq, Repr

structure Kept where
  input : Word
  literal : Word
  extra : Word
  count : Tape
deriving DecidableEq, Repr

def keep (r : CapArithmeticMachine.Result) : Kept :=
  ⟨r.source,r.literal,r.extra,r.count⟩

inductive Config
  | seed0 (j : Tape) (template : Word)
  | seed1 (j rounds : Tape) (template : Word)
  | exponent (template : Word) (c : RecipeWorkspaceTapeMachine.Config)
  | trim2 (j rounds exponent : Tape) (template : Word)
  | trim1 (j rounds exponent : Tape) (template : Word)
  | literal (j rounds exponent : Tape) (c : SpanWordTransformMachine.Config)
  | power (p : Held) (c : RecipePowerMachine.Config)
  | add (p : Held) (three : Word) (c : CapArithmeticMachine.Config)
  | scale (p : Held) (three : Word) (inc : Kept) (c : CapArithmeticMachine.Config)
  | done (p : Held) (three : Word) (inc : Kept) (r : CapArithmeticMachine.Result)
deriving DecidableEq, Repr

abbrev Control := RecipeWorkspaceTapeMachine.Phase ⊕ (SpanWordTransformMachine.Phase ⊕
  (RecipePowerMachine.Control ⊕ (CapArithmeticMachine.Control ⊕ (CapArithmeticMachine.Control ⊕ Fin 5))))

def control : Config → Control
  | .exponent _ c => .inl c.pc
  | .literal _ _ _ c => .inr (.inl c.pc)
  | .power _ c => .inr (.inr (.inl (RecipePowerMachine.control c)))
  | .add _ _ c => .inr (.inr (.inr (.inl (CapArithmeticMachine.control c))))
  | .scale _ _ _ c => .inr (.inr (.inr (.inr (.inl (CapArithmeticMachine.control c)))))
  | .seed0 .. => .inr (.inr (.inr (.inr (.inr 0))))
  | .seed1 .. => .inr (.inr (.inr (.inr (.inr 1))))
  | .trim2 .. => .inr (.inr (.inr (.inr (.inr 2))))
  | .trim1 .. => .inr (.inr (.inr (.inr (.inr 3))))
  | .done .. => .inr (.inr (.inr (.inr (.inr 4))))

def step : Config → Config
  | .seed0 j t => .seed1 j [()] t
  | .seed1 j s t => .exponent t (RecipeWorkspaceTapeMachine.start j (()::s))
  | .exponent t c =>
    match c with
    | ⟨.done,j,n,[],[],p⟩ => .trim2 j n p t
    | _ => .exponent t (RecipeWorkspaceTapeMachine.step c)
  | .trim2 j n (_::p) t => .trim1 j n p t
  | .trim1 j n (_::p) t => .literal j n p (SpanWordTransformMachine.start (.literal 3) t)
  | .literal j n p c =>
    match c with
    | ⟨.done,t,[],[],b⟩ => .power ⟨j,n,t⟩ (RecipePowerMachine.start p b)
    | _ => .literal j n p (SpanWordTransformMachine.step c)
  | .power p c =>
    match c with
    | .done b x => .add p b (CapArithmeticMachine.start .add1 x)
    | _ => .power p (RecipePowerMachine.step c)
  | .add p b c =>
    match c with
    | .done r => .scale p b (keep r) (CapArithmeticMachine.start .scale4 r.out)
    | _ => .add p b (CapArithmeticMachine.step c)
  | .scale p b u c =>
    match c with
    | .done r => .done p b u r
    | _ => .scale p b u (CapArithmeticMachine.step c)
  | c => c

def result : Config → Option Word
  | .done _ _ _ r => some r.out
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

theorem exponent_lift (t : Word) (n : ℕ) (q z : RecipeWorkspaceTapeMachine.Config)
    (h : RecipeWorkspaceTapeMachine.run n q=z) : Within n (.exponent t q) (.exponent t z) := by
  refine lift (.exponent t) RecipeWorkspaceTapeMachine.run RecipeWorkspaceTapeMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [RecipeWorkspaceTapeMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,l,n,x,s,w⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem literal_lift (j r e : Tape) (n : ℕ) (q z : SpanWordTransformMachine.Config)
    (h : SpanWordTransformMachine.run n q=z) : Within n (.literal j r e q) (.literal j r e z) := by
  refine lift (.literal j r e) SpanWordTransformMachine.run SpanWordTransformMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [SpanWordTransformMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,x,y,z,o⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem power_lift (p : Held) (n : ℕ) (q z : RecipePowerMachine.Config)
    (h : RecipePowerMachine.Within n q z) : Within n (.power p q) (.power p z) := by
  obtain ⟨k,hk,hr⟩ := h
  have he := lift (.power p) RecipePowerMachine.run RecipePowerMachine.step (fun c => ∃ x y, c=.done x y)
    (fun _ => rfl) (fun _ _ => rfl) (by rintro c ⟨x,y,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) k q z hr
  obtain ⟨i,hi,e⟩ := he
  exact ⟨i,hi.trans hk,e⟩

theorem add_lift (p : Held) (b : Word) (n : ℕ) (q z : CapArithmeticMachine.Config)
    (h : CapArithmeticMachine.Within n q z) : Within n (.add p b q) (.add p b z) := by
  obtain ⟨k,hk,hr⟩ := h
  have he := lift (.add p b) CapArithmeticMachine.run CapArithmeticMachine.step (fun c => ∃ r, c=.done r)
    (fun _ => rfl) (fun _ _ => rfl) (by rintro c ⟨r,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) k q z hr
  obtain ⟨i,hi,e⟩ := he
  exact ⟨i,hi.trans hk,e⟩

theorem scale_lift (p : Held) (b : Word) (u : Kept) (n : ℕ) (q z : CapArithmeticMachine.Config)
    (h : CapArithmeticMachine.Within n q z) : Within n (.scale p b u q) (.scale p b u z) := by
  obtain ⟨k,hk,hr⟩ := h
  have he := lift (.scale p b u) CapArithmeticMachine.run CapArithmeticMachine.step (fun c => ∃ r, c=.done r)
    (fun _ => rfl) (fun _ _ => rfl) (by rintro c ⟨r,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) k q z hr
  obtain ⟨i,hi,e⟩ := he
  exact ⟨i,hi.trans hk,e⟩

def price (w j : ℕ) := RecipeWorkspaceTapeMachine.price j 2+
  RecipePowerMachine.price w (2*j+3)+20*w^2+62*w+36

theorem physical_baseFactor {w j : ℕ} (t : Word) (ht : t.length=w)
    (h : baseFactor j<2^w) :
    ∃ ticks≤price w j,
      result (run ticks (.seed0 (List.replicate j ()) t))=
        some (bits w (baseFactor j)) := by
  let e := 2*j+3
  let b := 3^e
  let a := b+1
  let jn := List.replicate j ()
  let u := List.replicate 2 ()
  let exp := List.replicate e ()
  let p : Held := ⟨jn,u,t⟩
  have hval : baseFactor j=4*a := by unfold baseFactor a b e; congr 2
  have hf : 4*a<2^w := by rwa [hval] at h
  have hb : b<2^w := by change 4*(b+1)<2^w at hf; omega
  have ha : a<2^w := by omega
  have hpos : 0<b := by dsimp [b]; positivity
  have h4 : 4<2^w := by change 4*(b+1)<2^w at hf; omega
  have h3 : 3<2^w := by omega
  have e0 : run 2 (.seed0 jn t)=.exponent t (RecipeWorkspaceTapeMachine.start jn u) := rfl
  have w0 := exponent_lift t _ _ _ (RecipeWorkspaceTapeMachine.input j 2)
  have e1 : step (.exponent t ⟨.done,jn,u,[],[],List.replicate (j*2+5) ()⟩)=
    .trim2 jn u (List.replicate (j*2+5) ()) t := rfl
  have e2 : step (.trim2 jn u (List.replicate (j*2+5) ()) t)=
      .trim1 jn u (()::exp) t := by
    rw [show j*2+5=e+1+1 by unfold e; omega]
    rfl
  have e3 : step (.trim1 jn u (()::exp) t)=.literal jn u exp (SpanWordTransformMachine.start (.literal 3) t) := rfl
  have hl := SpanWordTransformMachine.literal_input 3 t
  rw [ht] at hl
  have h1 := literal_lift jn u exp _ _ _ hl
  have e4 : step (.literal jn u exp ⟨.done,t,[],[],bits w 3⟩)=
    .power p (RecipePowerMachine.start exp (bits w 3)) := rfl
  have hp := RecipePowerMachine.physical_powW (n := e) h3 (by decide : 0<3) hb
  rw [powW_spec w 3 e (by decide) h3 hb] at hp
  have h2 := power_lift p _ _ _ hp
  have e5 : step (.power p (.done (bits w 3) (bits w b)))=.add p (bits w 3)
    (CapArithmeticMachine.start .add1 (bits w b)) := rfl
  have h3' := add_lift p (bits w 3) _ _ _ (CapArithmeticMachine.physical_add1 ha)
  let r : CapArithmeticMachine.Result := ⟨bits w b,bits w 1,[],[],bits w a⟩
  have e6 : step (.add p (bits w 3) (.done r))=
    .scale p (bits w 3) (keep r) (CapArithmeticMachine.start .scale4 (bits w a)) := rfl
  have h4' := scale_lift p (bits w 3) (keep r) _ _ _ (CapArithmeticMachine.physical_scale4 h4 ha hf)
  let out : CapArithmeticMachine.Result := ⟨bits w a,bits w 4,[],[],bits w (4*a)⟩
  have e7 : step (.scale p (bits w 3) (keep r) (.done out))=
    .done p (bits w 3) (keep r) out := rfl
  have hs := join (join (join (join (show Within 2 _ _ from ⟨2,le_rfl,e0⟩) w0) (one e1)) (one e2)) (one e3)
  have hm := join (join (join (join (join (join hs h1) (one e4)) h2) (one e5)) h3') (one e6)
  obtain ⟨ticks,hk,he⟩ := join (join hm h4') (one e7)
  refine ⟨ticks,?_,by rw [he,hval]; rfl⟩
  simp only [SpanWordTransformMachine.price] at hk
  unfold price
  change ticks≤RecipeWorkspaceTapeMachine.price j 2+RecipePowerMachine.price w e+20*w^2+62*w+36
  omega

end Patience.Orders.Query.RecipeBaseFactorMachine
