module
public import Patience.OrdersRecipeGeneratedExchange

/-! # Actual Paley factor size prefix
The source Paley size 3^(2j+1)+1 is the exact intermediate output
of the raised factor's already checked physical arithmetic, before
its final multiplication by 36. This proof stops at that state. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePaleySizeDegree

open Patience.Orders.Binary

def prefixPrice (w j : ℕ) := RecipeWorkspaceTapeMachine.price j 2+
  RecipePowerMachine.price w (2*j+1)+33*w+25

section
open RecipeRaisedFactorMachine
theorem physical_size_prefix {w j : ℕ} (t : Word) (ht : t.length=w)
    (h : size (.paley j)<2^w) :
    ∃ ticks≤prefixPrice w j,
      RecipeRaisedFactorMachine.run ticks (RecipeRaisedFactorMachine.start (List.replicate j ()) t)=
        .prepare (.add ⟨List.replicate j (),List.replicate 2 (),t⟩ (bits w 3)
          (.done ⟨bits w (3^(2*j+1)),bits w 1,[],[],bits w (size (.paley j))⟩)) := by
  let e := 2*j+1
  let b := 3^e
  let a := b+1
  let jn := List.replicate j ()
  let u := List.replicate 2 ()
  let exp := List.replicate e ()
  let p : RecipeBaseFactorMachine.Held := ⟨jn,u,t⟩
  have ha : a<2^w := h
  have hb : b<2^w := by change b+1<2^w at ha; omega
  have hge : 3≤b := by
    have H := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤e by unfold e; omega)
    simpa only [pow_one,b] using H
  have h3 : 3<2^w := hge.trans_lt hb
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
  have hs := join (join (join (show Within 2 _ _ from ⟨2,le_rfl,e0⟩) w0) (one e1))
    (show Within 4 _ _ from ⟨4,le_rfl,e2⟩)
  have hm := join (join (join (join (join hs h1) (one e3)) h2) (one e4)) h3'
  obtain ⟨i,hi,he⟩ := hm
  refine ⟨i,?_,he⟩
  simp only [SpanWordTransformMachine.price] at hi
  unfold prefixPrice
  change i≤RecipeWorkspaceTapeMachine.price j 2+RecipePowerMachine.price w e+33*w+25
  omega

end

abbrev Source := RecipeRaisedFactorMachine.Config

inductive Config
  | source (c : Source)
  | done (p : RecipeBaseFactorMachine.Held) (three : List Bool) (r : CapArithmeticMachine.Result)
deriving DecidableEq, Repr

abbrev Control := RecipeRaisedFactorMachine.Control ⊕ Unit

def control : Config → Control
  | .source c => .inl (RecipeRaisedFactorMachine.control c)
  | .done _ _ _ => .inr ()

def step : Config → Config
  | .source (.prepare (.add p b (.done r))) => .done p b r
  | .source c => .source (RecipeRaisedFactorMachine.step c)
  | .done p b r => .done p b r

def start (j : List Unit) (t : List Bool) : Config := .source (RecipeRaisedFactorMachine.start j t)

def run : ℕ → Config → Config
  | 0,c => c
  | k+1,c => run k (step c)

def pastSize : Source → Bool
  | .literal _ _ _ | .wire _ _ _ | .mul _ _ _ | .done _ _ _ _ => true
  | _ => false

theorem past_step (c : Source) (h : pastSize c=true) : pastSize (RecipeRaisedFactorMachine.step c)=true := by
  cases c with
  | literal f a c =>
    simp only [RecipeRaisedFactorMachine.step]
    split <;> first | rfl | contradiction
  | wire f a c =>
    simp only [RecipeRaisedFactorMachine.step]
    split <;> first | rfl | contradiction
  | mul f d c =>
    simp only [RecipeRaisedFactorMachine.step]
    split <;> first | rfl | contradiction
  | done _ _ _ _ => rfl
  | _ => cases h

theorem past_run (k : ℕ) (c : Source) (h : pastSize c=true) :
    pastSize (RecipeRaisedFactorMachine.run k c)=true := by
  induction k generalizing c with
  | zero => exact h
  | succ k ih => exact ih _ (past_step c h)

theorem source_lift (k : ℕ) (q z : Source) (h : RecipeRaisedFactorMachine.run k q=z) (hz : pastSize z=false) :
    run k (.source q)=.source z := by
  induction k generalizing q with
  | zero =>
    change q=z at h
    subst z
    rfl
  | succ k ih =>
    let stop : Source → Prop := fun c => ∃ p b r, c=.prepare (.add p b (.done r))
    classical
    by_cases hp : stop q
    · obtain ⟨p,b,r,rfl⟩ := hp
      have he : pastSize (RecipeRaisedFactorMachine.step (.prepare (.add p b (.done r))))=true := rfl
      have hh := past_run k _ he
      change RecipeRaisedFactorMachine.run k (RecipeRaisedFactorMachine.step (.prepare (.add p b (.done r))))=z at h
      rw [h,hz] at hh
      cases hh
    · have e : step (.source q)=.source (RecipeRaisedFactorMachine.step q) := by
        cases q with
        | prepare c =>
          cases c with
          | add p b c => cases c <;> first | rfl | exact False.elim (hp ⟨_,_,_,rfl⟩)
          | _ => rfl
        | _ => rfl
      rw [run,e]
      exact ih _ h

def price (w j : ℕ) := prefixPrice w j+1

theorem physical_size {w j : ℕ} (t : List Bool) (ht : t.length=w) (h : size (.paley j)<2^w) :
    ∃ k≤price w j, run k (start (List.replicate j ()) t)=
      .done ⟨List.replicate j (),List.replicate 2 (),t⟩ (bits w 3)
        ⟨bits w (3^(2*j+1)),bits w 1,[],[],bits w (size (.paley j))⟩ := by
  obtain ⟨k,hk,he⟩ := physical_size_prefix t ht h
  have h0 := source_lift k _ _ he rfl
  have hc (a b : ℕ) (q : Config) : run (a+b) q=run b (run a q) := by
    induction a generalizing q with
    | zero => simp [run]
    | succ a ih => rw [Nat.succ_add]; exact ih _
  exact ⟨k+1,Nat.add_le_add_right hk 1,by rw [hc,start,h0]; rfl⟩

end Patience.Orders.Query.RecipePaleySizeDegree
