module
public import Patience.OrdersRecipeExchangeArithmetic
public import Patience.OrdersRecipeRaisedFactorMachine
public import Patience.OrdersRecipeReserveNodeOwner

/-! # Generate and evaluate the literal source exchangeCode
The two actual generated stock factors start from one stored unary
level and one width template. Move their physical owners between
the source leaf computations, park exact residuals, then run the
source two finite powers and binary multiplication. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGeneratedExchange

open Patience.Orders.Binary

section RaisedFrame
open RecipeRaisedFactorMachine

def raisedFrame (w j : ℕ) (t : List Bool) : RecipeRaisedFactorMachine.Frame :=
  let b := 3^(2*j+1)
  ⟨⟨List.replicate j (),List.replicate 2 (),t⟩,bits w 3,
    RecipeBaseFactorMachine.keep ⟨bits w b,bits w 1,[],[],bits w (b+1)⟩⟩

theorem physical_raised_banks {w j : ℕ} (t : Word) (ht : t.length=w)
    (h : raisedFactor j<2^w) :
    ∃ ticks≤RecipeRaisedFactorMachine.price w j, ∃ f,
      RecipeRaisedFactorMachine.run ticks (RecipeRaisedFactorMachine.start (List.replicate j ()) t)=
        .done f (bits w (3^(2*j+1)+1)) (bits w 36) (bits w (raisedFactor j)) ∧
      f.p.level=List.replicate j () ∧ f.p.template=t ∧ f=raisedFrame w j t := by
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
  refine ⟨ticks,?_,f,he,rfl,rfl,rfl⟩
  simp only [SpanWordTransformMachine.price,RecipeLiteral36Machine.price,
    SqrtSquareWireMachine.price,MultiplicationMachine.sameWidth_price] at hk
  unfold RecipeRaisedFactorMachine.price
  change ticks≤RecipeWorkspaceTapeMachine.price j 2+RecipePowerMachine.price w e+20*w^2+62*w+38
  omega

end RaisedFrame

abbrev Word := List Bool
abbrev Tape := List Unit

structure BaseSaved where
  rounds : Tape
  three : Word
  increment : RecipeBaseFactorMachine.Kept
  product : RecipeBaseFactorMachine.Kept
deriving DecidableEq, Repr

structure Parked where
  base : BaseSaved
  raised : RecipeRaisedFactorMachine.Frame
  input : Word
  literal : Word
deriving DecidableEq, Repr

def exactParked (w j : ℕ) (t : Word) : Parked :=
  let a := 3^(2*j+3)
  let b := 3^(2*j+1)
  ⟨⟨[(),()],bits w 3,
    RecipeBaseFactorMachine.keep ⟨bits w a,bits w 1,[],[],bits w (a+1)⟩,
    RecipeBaseFactorMachine.keep ⟨bits w (a+1),bits w 4,[],[],bits w (baseFactor j)⟩⟩,
    raisedFrame w j t,bits w (b+1),bits w 36⟩

inductive Config
  | base (m : Fin 13) (c : RecipeBaseFactorMachine.Config)
  | raised (m : Fin 13) (f : BaseSaved) (a : Word) (c : RecipeRaisedFactorMachine.Config)
  | exchange (p : Parked) (c : RecipeExchangeArithmetic.Config)
deriving DecidableEq, Repr

abbrev Control := (Fin 13 × RecipeBaseFactorMachine.Control) ⊕
  ((Fin 13 × RecipeRaisedFactorMachine.Control) ⊕ RecipeExchangeArithmetic.Control)

def control : Config → Control
  | .base m c => .inl (m,RecipeBaseFactorMachine.control c)
  | .raised m _ _ c => .inr (.inl (m,RecipeRaisedFactorMachine.control c))
  | .exchange _ c => .inr (.inr (RecipeExchangeArithmetic.control c))

def step : Config → Config
  | .base m (.done p b i r) =>
    .raised m ⟨p.rounds,b,i,RecipeBaseFactorMachine.keep r⟩ r.out
      (RecipeRaisedFactorMachine.start p.level p.template)
  | .base m c => .base m (RecipeBaseFactorMachine.step c)
  | .raised m f a (.done p x d b) => .exchange ⟨f,p,x,d⟩ (RecipeExchangeArithmetic.start m a b)
  | .raised m f a c => .raised m f a (RecipeRaisedFactorMachine.step c)
  | .exchange p c => .exchange p (RecipeExchangeArithmetic.step c)

def start (j : Tape) (t : Word) (m : Fin 13) : Config := .base m (.seed0 j t)

def result : Config → Option Word
  | .exchange _ c => RecipeExchangeArithmetic.result c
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

theorem base_lift (m : Fin 13) (k : ℕ) (q z : RecipeBaseFactorMachine.Config)
    (h : RecipeBaseFactorMachine.run k q=z) : Within k (.base m q) (.base m z) := by
  refine lift (.base m) RecipeBaseFactorMachine.run RecipeBaseFactorMachine.step
    (fun c => ∃ p b a r, c=.done p b a r) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨p,b,a,r,rfl⟩
    rfl
  · intro c hc
    cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,rfl⟩)

theorem raised_lift (m : Fin 13) (f : BaseSaved) (a : Word) (k : ℕ) (q z : RecipeRaisedFactorMachine.Config)
    (h : RecipeRaisedFactorMachine.run k q=z) : Within k (.raised m f a q) (.raised m f a z) := by
  refine lift (.raised m f a) RecipeRaisedFactorMachine.run RecipeRaisedFactorMachine.step
    (fun c => ∃ p x d b, c=.done p x d b) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨p,x,d,b,rfl⟩
    rfl
  · intro c hc
    cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,rfl⟩)

theorem exchange_run (f : Parked) (k : ℕ) (c : RecipeExchangeArithmetic.Config) :
    run k (.exchange f c)=.exchange f (RecipeExchangeArithmetic.run k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih _

def price (w j : ℕ) (m : Fin 13) := RecipeBaseFactorMachine.price w j+
  RecipeRaisedFactorMachine.price w j+RecipeExchangeArithmetic.price w m+2

theorem physical_generated_exchange {w j : ℕ} (t : Word) (ht : t.length=w) (m : Fin 13)
    (ha : baseFactor j<2^w) (hb : raisedFactor j<2^w) (hf : (exchangeCode j m.val).val<2^w) :
    ∃ k≤price w j m, ∃ p,
      run k (start (List.replicate j ()) t m)=
        .exchange p (.done (bits w (baseFactor j)) (bits w (raisedFactor j))
          (bits w (baseFactor j^(12-m.val))) (bits w (raisedFactor j^m.val))
          (bits w (exchangeCode j m.val).val)) ∧
      p.raised.p.level=List.replicate j () ∧ p.raised.p.template=t ∧ p=exactParked w j t := by
  let a := baseFactor j
  let b := raisedFactor j
  let A := bits w a
  let B := bits w b
  let u := List.replicate j ()
  obtain ⟨k,hk,he⟩ := RecipeReserveNodeOwner.physical_baseFactor_banks t ht ha
  obtain ⟨i,hi,eh⟩ := base_lift m k _ _ he
  let n := 3^(2*j+3)
  let inc := RecipeBaseFactorMachine.keep ⟨bits w n,bits w 1,[],[],bits w (n+1)⟩
  let f : BaseSaved := ⟨[(),()],bits w 3,inc,RecipeBaseFactorMachine.keep
    ⟨bits w (n+1),bits w 4,[],[],A⟩⟩
  have H0 : Within (RecipeBaseFactorMachine.price w j) (start u t m) (.base m (RecipeReserveNodeOwner.baseEnd w j t)) :=
    ⟨i,hi.trans hk,eh⟩
  have e0 : step (.base m (RecipeReserveNodeOwner.baseEnd w j t))=.raised m f A (RecipeRaisedFactorMachine.start u t) := rfl
  obtain ⟨k',hk',p,he',hlevel,htemp,hspec⟩ := physical_raised_banks t ht hb
  obtain ⟨i',hi',eh'⟩ := raised_lift m f A k' _ _ he'
  let x := bits w (3^(2*j+1)+1)
  let d := bits w 36
  let g : Parked := ⟨f,p,x,d⟩
  have H1 : Within (RecipeRaisedFactorMachine.price w j) (.raised m f A (RecipeRaisedFactorMachine.start u t))
      (.raised m f A (.done p x d B)) := ⟨i',hi'.trans hk',eh'⟩
  have e1 : step (.raised m f A (.done p x d B))=.exchange g (RecipeExchangeArithmetic.start m A B) := rfl
  have ha0 : 0<a := by unfold a baseFactor; positivity
  have hb0 : 0<b := by unfold b raisedFactor; positivity
  have eq : (exchangeCode j m.val).val=a^(12-m.val)*b^m.val := rfl
  obtain ⟨k'',hk'',he''⟩ := RecipeExchangeArithmetic.physical_exchange_arithmetic m ha hb ha0 hb0
    (by rwa [←eq])
  have H2 : Within (RecipeExchangeArithmetic.price w m) (.exchange g (RecipeExchangeArithmetic.start m A B))
      (.exchange g (.done A B (bits w (a^(12-m.val))) (bits w (b^m.val)) (bits w (exchangeCode j m.val).val))) :=
    ⟨k'',hk'',by rw [exchange_run,he'',eq]⟩
  obtain ⟨l,hl,eq'⟩ := join (join (join (join H0 (one e0)) H1) (one e1)) H2
  exact ⟨l,by unfold price; omega,g,eq',hlevel,htemp,by dsimp [g]; rw [hspec]; rfl⟩

theorem source_factor_fits (L R j : ℕ) (hj : j+1≤L) :
    baseFactor j<2^(W L R) ∧ raisedFactor j<2^(W L R) := by
  have h0 := exchangeWidth j 0 L R hj (by decide)
  have h1 := exchangeWidth j 12 L R hj (by decide)
  have a : baseFactor j^12<2^(W L R) := by
    simpa only [exchangeCode_val,exchange,Nat.sub_zero,pow_zero,Nat.mul_one] using h0
  have b : raisedFactor j^12<2^(W L R) := by
    simpa only [exchangeCode_val,exchange,Nat.sub_self,pow_zero,Nat.one_mul] using h1
  exact ⟨(Nat.le_self_pow (by decide : 12≠0) _).trans_lt a,
    (Nat.le_self_pow (by decide : 12≠0) _).trans_lt b⟩

theorem physical_exchangeCode (L R j : ℕ) (hj : j+1≤L) (t : Word) (ht : t.length=W L R) (m : Fin 13) :
    let w := W L R
    ∃ k≤price w j m,
      result (run k (start (List.replicate j ()) t m))=some (bits w (exchangeCode j m.val).val) := by
  obtain ⟨ha,hb⟩ := source_factor_fits L R j hj
  obtain ⟨k,hk,p,he,_,_⟩ := physical_generated_exchange t ht m ha hb
    (exchangeWidth j m.val L R hj (by omega : m.val≤12))
  exact ⟨k,hk,by rw [he]; rfl⟩

end Patience.Orders.Query.RecipeGeneratedExchange
