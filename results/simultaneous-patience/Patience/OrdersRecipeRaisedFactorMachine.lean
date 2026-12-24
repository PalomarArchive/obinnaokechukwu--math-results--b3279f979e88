module
public import Patience.OrdersRecipeLiteral36Machine

/-! # Actual raisedFactor stock leaf
Share the verified source exponent/power/increment phases with the
base leaf. Two additional physical unary pops yield the raised
exponent. Literal 36 is generated without any supplied constant bits;
the restored template stays live while the actual multiplication runs. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeRaisedFactorMachine

open Patience.Orders.Binary

abbrev Base := RecipeBaseFactorMachine.Config
abbrev Lit36 := RecipeLiteral36Machine.Config
abbrev Wire := SqrtSquareWireMachine.Config
abbrev Mul := MultiplicationMachine.Config
abbrev Word := List Bool
abbrev Tape := List Unit

structure Frame where
  p : RecipeBaseFactorMachine.Held
  three : Word
  inc : RecipeBaseFactorMachine.Kept
deriving DecidableEq, Repr

inductive Config
  | seed (c : Base)
  | trim (j rounds remaining : Tape) (t : Word)
  | prepare (c : Base)
  | literal (f : Frame) (a : Word) (c : Lit36)
  | wire (f : Frame) (a : Word) (c : Wire)
  | mul (f : Frame) (d : Word) (c : Mul)
  | done (f : Frame) (a d out : Word)
deriving DecidableEq, Repr

abbrev Control := RecipeBaseFactorMachine.Control ⊕ (Unit ⊕
  (RecipeBaseFactorMachine.Control ⊕ (RecipeLiteral36Machine.Control ⊕
    (SqrtSquareWireMachine.Phase ⊕ ((MultiplicationMachine.Phase × AdditionMachine.Control) ⊕ Unit)))))

def control : Config → Control
  | .seed c => .inl (RecipeBaseFactorMachine.control c)
  | .trim _ _ _ _ => .inr (.inl ())
  | .prepare c => .inr (.inr (.inl (RecipeBaseFactorMachine.control c)))
  | .literal _ _ c => .inr (.inr (.inr (.inl (RecipeLiteral36Machine.control c))))
  | .wire _ _ c => .inr (.inr (.inr (.inr (.inl c.pc))))
  | .mul _ _ c => .inr (.inr (.inr (.inr (.inr (.inl (c.pc,c.sub.pc))))))
  | .done _ _ _ _ => .inr (.inr (.inr (.inr (.inr (.inr ())))))

def start (j : Tape) (t : Word) : Config := .seed (.seed0 j t)

def step : Config → Config
  | .seed (.trim2 j r (()::es) t) => .trim j r es t
  | .seed c => .seed (RecipeBaseFactorMachine.step c)
  | .trim j r (()::es) t => .prepare (.trim2 j r es t)
  | .prepare (.add p b (.done r)) => .literal
      ⟨{p with template := []},b,RecipeBaseFactorMachine.keep r⟩ r.out (.take p.template)
  | .prepare c => .prepare (RecipeBaseFactorMachine.step c)
  | .literal f a (.scan ⟨.done,t,[],[],d⟩) =>
      .wire {f with p := {f.p with template := t}} a (SqrtSquareWireMachine.start d)
  | .literal f a c => .literal f a (RecipeLiteral36Machine.step c)
  | .wire f a ⟨.done,d,[],rev⟩ => .mul f d (MultiplicationMachine.start rev a)
  | .wire f a c => .wire f a (SqrtSquareWireMachine.step c)
  | .mul f d ⟨.done,[],a,out,[],[],⟨.done,[],[],[]⟩⟩ => .done f a d out
  | .mul f d c => .mul f d (MultiplicationMachine.step c)
  | c => c

def result : Config → Option Word
  | .done _ _ _ x => some x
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

theorem seed_lift (t : Word) (n : ℕ) (q z : RecipeWorkspaceTapeMachine.Config)
    (h : RecipeWorkspaceTapeMachine.run n q=z) :
    Within n (.seed (.exponent t q)) (.seed (.exponent t z)) := by
  refine lift (fun c => .seed (.exponent t c)) RecipeWorkspaceTapeMachine.run RecipeWorkspaceTapeMachine.step
    (fun c => c.pc=.done) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [RecipeWorkspaceTapeMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,l,n,x,s,w⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem literal3_lift (j r e : Tape) (n : ℕ) (q z : SpanWordTransformMachine.Config)
    (h : SpanWordTransformMachine.run n q=z) :
    Within n (.prepare (.literal j r e q)) (.prepare (.literal j r e z)) := by
  refine lift (fun c => .prepare (.literal j r e c)) SpanWordTransformMachine.run SpanWordTransformMachine.step
    (fun c => c.pc=.done) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [SpanWordTransformMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,x,y,z,o⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem power_lift (p : RecipeBaseFactorMachine.Held) (n : ℕ) (q z : RecipePowerMachine.Config)
    (h : RecipePowerMachine.Within n q z) : Within n (.prepare (.power p q)) (.prepare (.power p z)) := by
  obtain ⟨k,hk,hr⟩ := h
  have he := lift (fun c => .prepare (.power p c)) RecipePowerMachine.run RecipePowerMachine.step
    (fun c => ∃ x y, c=.done x y) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨x,y,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) k q z hr
  obtain ⟨i,hi,e⟩ := he
  exact ⟨i,hi.trans hk,e⟩

theorem add_lift (p : RecipeBaseFactorMachine.Held) (b : Word) (n : ℕ) (q z : CapArithmeticMachine.Config)
    (h : CapArithmeticMachine.Within n q z) : Within n (.prepare (.add p b q)) (.prepare (.add p b z)) := by
  obtain ⟨k,hk,hr⟩ := h
  have he := lift (fun c => .prepare (.add p b c)) CapArithmeticMachine.run CapArithmeticMachine.step
    (fun c => ∃ r, c=.done r) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨r,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) k q z hr
  obtain ⟨i,hi,e⟩ := he
  exact ⟨i,hi.trans hk,e⟩

theorem literal36_lift (f : Frame) (a : Word) (n : ℕ) (q z : Lit36)
    (h : RecipeLiteral36Machine.run n q=z) : Within n (.literal f a q) (.literal f a z) := by
  let stop : Lit36 → Prop := fun c => ∃ t d, c=.scan ⟨.done,t,[],[],d⟩
  refine lift (.literal f a) RecipeLiteral36Machine.run RecipeLiteral36Machine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · rintro c ⟨t,d,rfl⟩
    rfl
  · intro c hc
    apply Classical.byContradiction
    intro hn
    cases c with
    | scan p =>
      rcases p with ⟨pc,t,s,v,d⟩
      cases pc <;> try exact hn rfl
      cases s <;> cases v <;> first | exact hn rfl | exact hc ⟨_,_,rfl⟩
    | _ => cases a <;> exact hn rfl

theorem wire_lift (f : Frame) (a : Word) (n : ℕ) (q z : Wire)
    (h : SqrtSquareWireMachine.run n q=z) : Within n (.wire f a q) (.wire f a z) := by
  let stop : Wire → Prop := fun c => ∃ t rev, c=⟨.done,t,[],rev⟩
  refine lift (.wire f a) SqrtSquareWireMachine.run SqrtSquareWireMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · rintro c ⟨t,rev,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,t,s,v⟩
    cases pc <;> try rfl
    cases s <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem mul_lift (f : Frame) (d : Word) (n : ℕ) (q z : Mul)
    (h : MultiplicationMachine.run n q=z) : Within n (.mul f d q) (.mul f d z) := by
  let stop : Mul → Prop := fun c => ∃ a x, c=⟨.done,[],a,x,[],[],MultiplicationMachine.cleanInner⟩
  refine lift (.mul f d) MultiplicationMachine.run MultiplicationMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · rintro c ⟨a,x,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,rem,a,x,u,v,⟨sp,i,acc,out⟩⟩
    cases pc <;> try rfl
    cases rem <;> cases u <;> cases v <;> try rfl
    cases sp <;> try rfl
    cases i <;> cases acc <;> cases out <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

def price (w j : ℕ) := RecipeWorkspaceTapeMachine.price j 2+
  RecipePowerMachine.price w (2*j+1)+20*w^2+62*w+38

theorem physical_raisedFactor {w j : ℕ} (t : Word) (ht : t.length=w)
    (h : raisedFactor j<2^w) :
    ∃ ticks≤price w j,
      result (run ticks (start (List.replicate j ()) t))=
        some (bits w (raisedFactor j)) := by
  let e := 2*j+1
  let b := 3^e
  let a := b+1
  let jn := List.replicate j ()
  let u := List.replicate 2 ()
  let exp := List.replicate e ()
  let p : RecipeBaseFactorMachine.Held := ⟨jn,u,t⟩
  have hval : raisedFactor j=36*a := rfl
  have hf : 36*a<2^w := by rwa [hval] at h
  have hb : b<2^w := by change 36*(b+1)<2^w at hf; omega
  have ha : a<2^w := by omega
  have hb0 : 0<b := by dsimp [b]; positivity
  have h36 : 36<2^w := by change 36*(b+1)<2^w at hf; omega
  have h3 : 3<2^w := by omega
  have e0 : run 2 (start jn t)=.seed (.exponent t (RecipeWorkspaceTapeMachine.start jn u)) := rfl
  have w0 := seed_lift t _ _ _ (RecipeWorkspaceTapeMachine.input j 2)
  have e1 : step (.seed (.exponent t ⟨.done,jn,u,[],[],List.replicate (j*2+5) ()⟩))=
      .seed (.trim2 jn u (List.replicate (j*2+5) ()) t) := rfl
  have hx : List.replicate (j*2+5) ()=()::()::()::()::exp := by
    rw [show j*2+5=e+1+1+1+1 by unfold e; omega]
    rfl
  have e2 : run 4 (.seed (.trim2 jn u (List.replicate (j*2+5) ()) t))=
    .prepare (.literal jn u exp (SpanWordTransformMachine.start (.literal 3) t)) := by rw [hx]; rfl
  have hl := SpanWordTransformMachine.literal_input 3 t
  rw [ht] at hl
  have h1 := literal3_lift jn u exp _ _ _ hl
  have e3 : step (.prepare (.literal jn u exp ⟨.done,t,[],[],bits w 3⟩))=
    .prepare (.power p (RecipePowerMachine.start exp (bits w 3))) := rfl
  have hp := RecipePowerMachine.physical_powW (n := e) h3 (by decide : 0<3) hb
  rw [powW_spec w 3 e (by decide) h3 hb] at hp
  have h2 := power_lift p _ _ _ hp
  have e4 : step (.prepare (.power p (.done (bits w 3) (bits w b))))=.prepare
    (.add p (bits w 3) (CapArithmeticMachine.start .add1 (bits w b))) := rfl
  have h3' := add_lift p (bits w 3) _ _ _ (CapArithmeticMachine.physical_add1 ha)
  let r : CapArithmeticMachine.Result := ⟨bits w b,bits w 1,[],[],bits w a⟩
  let f : Frame := ⟨p,bits w 3,RecipeBaseFactorMachine.keep r⟩
  let f0 : Frame := {f with p := {p with template := []}}
  have e5 : step (.prepare (.add p (bits w 3) (.done r)))=
    .literal f0 (bits w a) (.take t) := rfl
  have hn : 0<w := by
    by_contra hh
    have hw : w=0 := by omega
    simp [hw] at h36
  have h6 : RecipeLiteral36Machine.run (RecipeLiteral36Machine.price w) (.take t)=
      .scan ⟨.done,t,[],[],bits w 36⟩ := by
    cases t with
    | nil => simp at ht; omega
    | cons x xs => simpa only [←ht,List.length_cons] using RecipeLiteral36Machine.physical_nonempty x xs
  have h7 := literal36_lift f0 (bits w a) _ _ _ h6
  have e6 : step (.literal f0 (bits w a) (.scan ⟨.done,t,[],[],bits w 36⟩))=
      .wire f (bits w a) (SqrtSquareWireMachine.start (bits w 36)) := rfl
  have hw := SqrtSquareWireMachine.physical_square_wires (bits w 36)
  simp only [bits_length] at hw
  have h8 := wire_lift f (bits w a) _ _ _ hw
  have e7 : step (.wire f (bits w a) ⟨.done,bits w 36,[],(bits w 36).reverse⟩)=
      .mul f (bits w 36) (MultiplicationMachine.start (bits w 36).reverse (bits w a)) := rfl
  have h9 := mul_lift f (bits w 36) _ _ _ (MultiplicationMachine.mulW_input_value w 36 a h36 ha hf)
  have e8 : step (.mul f (bits w 36)
      ⟨.done,[],bits w a,bits w (36*a),[],[],MultiplicationMachine.cleanInner⟩)=
      .done f (bits w a) (bits w 36) (bits w (36*a)) := rfl
  have hs := join (join (join (show Within 2 _ _ from ⟨2,le_rfl,e0⟩) w0) (one e1))
    (show Within 4 _ _ from ⟨4,le_rfl,e2⟩)
  have hm := join (join (join (join (join (join hs h1) (one e3)) h2) (one e4)) h3') (one e5)
  have ho := join (join (join (join (join (join hm h7) (one e6)) h8) (one e7)) h9) (one e8)
  obtain ⟨ticks,hk,he⟩ := ho
  refine ⟨ticks,?_,by rw [he,hval]; rfl⟩
  simp only [SpanWordTransformMachine.price,RecipeLiteral36Machine.price,
    SqrtSquareWireMachine.price,MultiplicationMachine.sameWidth_price] at hk
  unfold price
  change ticks≤RecipeWorkspaceTapeMachine.price j 2+RecipePowerMachine.price w e+20*w^2+62*w+38
  omega

end Patience.Orders.Query.RecipeRaisedFactorMachine
