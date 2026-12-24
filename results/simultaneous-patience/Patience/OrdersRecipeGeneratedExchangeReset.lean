module
public import Patience.OrdersRecipeStockWordDrain

/-! # Actual generated exchange with clean physical continuation
The known fourteen distinct occupied word banks enter the physical
finite bank drain once, and the two genuine round tapes get popped.
The original unary level, template and resulting exchange word are
the only remaining owners at the exact continuation. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGeneratedExchangeReset

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit

structure Keep where
  level : Tape
  template : Word
  factor : Word
deriving DecidableEq, Repr

def wordBanks (a b c d e f g h i j k l m n : Word) : RecipeStockWordDrain.Banks 14 :=
  ![a,b,c,d,e,f,g,h,i,j,k,l,m,n]

inductive Config
  | exchange (c : RecipeGeneratedExchange.Config)
  | drain (p : Keep) (a b : Tape) (c : RecipeStockWordDrain.Config 14)
  | rounds (p : Keep) (a b : Tape)
  | done (p : Keep)

abbrev Control := RecipeGeneratedExchange.Control ⊕ (Fin 15 ⊕ Bool)

def control : Config → Control
  | .exchange c => .inl (RecipeGeneratedExchange.control c)
  | .drain _ _ _ c => .inr (.inl c.pc)
  | .rounds _ _ _ => .inr (.inr false)
  | .done _ => .inr (.inr true)

def step : Config → Config
  | .exchange (.exchange f (.done l m n o y)) =>
    match f with
    | ⟨⟨rb,a,⟨b,c,[],[]⟩,⟨d,e,[],[]⟩⟩,⟨⟨j,rr,t⟩,f,⟨g,h,[],[]⟩⟩,i,k⟩ =>
      .drain ⟨j,t,y⟩ rb rr (RecipeStockWordDrain.start (wordBanks a b c d e f g h i k l m n o))
    | _ => .exchange (.exchange f (.done l m n o y))
  | .exchange c => .exchange (RecipeGeneratedExchange.step c)
  | .drain p a b c =>
    if c.pc.val=14 then .rounds p a b
    else .drain p a b (RecipeStockWordDrain.step c)
  | .rounds p (()::a) b => .rounds p a b
  | .rounds p [] (()::b) => .rounds p [] b
  | .rounds p [] [] => .done p
  | .done p => .done p

def start (j : Tape) (t : Word) (m : Fin 13) : Config := .exchange (RecipeGeneratedExchange.start j t m)

def result : Config → Option Keep
  | .done p => some p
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

theorem exchange_lift (k : ℕ) (q z : RecipeGeneratedExchange.Config)
    (h : RecipeGeneratedExchange.run k q=z) : Within k (.exchange q) (.exchange z) := by
  let stop : RecipeGeneratedExchange.Config → Prop := fun c =>
    ∃ f a b x y out, c=.exchange f (.done a b x y out)
  refine lift Config.exchange RecipeGeneratedExchange.run RecipeGeneratedExchange.step stop
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨f,a,b,x,y,o,rfl⟩
    rfl
  · intro c hc
    cases c with
    | exchange p d => cases d <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,_,_,rfl⟩)
    | _ => rfl

theorem drain_lift (p : Keep) (a b : Tape) (k : ℕ) (q z : RecipeStockWordDrain.Config 14)
    (h : RecipeStockWordDrain.run k q=z) : Within k (.drain p a b q) (.drain p a b z) := by
  refine lift (.drain p a b) RecipeStockWordDrain.run RecipeStockWordDrain.step
    (fun c => c.pc.val=14) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · intro c hc
    have hh : ¬c.pc.val<14 := by omega
    simp only [RecipeStockWordDrain.step,hh,↓reduceDIte]
  · intro c hc
    simp only [step,hc,ite_false]

def price (w j : ℕ) (m : Fin 13) := RecipeGeneratedExchange.price w j m+14*(w+1)+7

theorem physical_reset {w j : ℕ} (t : Word) (ht : t.length=w) (m : Fin 13)
    (ha : baseFactor j<2^w) (hb : raisedFactor j<2^w) (hf : (exchangeCode j m.val).val<2^w) :
    Within (price w j m) (start (List.replicate j ()) t m)
      (.done ⟨List.replicate j (),t,bits w (exchangeCode j m.val).val⟩) := by
  let out := bits w (exchangeCode j m.val).val
  let p : Keep := ⟨List.replicate j (),t,out⟩
  let a := bits w (baseFactor j)
  let b := bits w (raisedFactor j)
  let x := bits w (baseFactor j^(12-m.val))
  let y := bits w (raisedFactor j^m.val)
  let B := RecipeGeneratedExchange.exactParked w j t
  let banks := wordBanks B.base.three B.base.increment.input B.base.increment.literal
    B.base.product.input B.base.product.literal B.raised.three B.raised.inc.input
    B.raised.inc.literal B.input B.literal a b x y
  obtain ⟨k,hk,q,he,_,_,hq⟩ := RecipeGeneratedExchange.physical_generated_exchange t ht m ha hb hf
  rw [hq] at he
  obtain ⟨i,hi,ei⟩ := exchange_lift k _ _ he
  have h0 : Within (RecipeGeneratedExchange.price w j m) (start (List.replicate j ()) t m) _ :=
    ⟨i,hi.trans hk,ei⟩
  have e0 : step (.exchange (.exchange B (.done a b x y out)))=
      .drain p [(),()] [(),()] (RecipeStockWordDrain.start banks) := rfl
  have hbnd (i : Fin 14) : (banks i).length≤w := by
    fin_cases i <;> simp [banks,wordBanks,B,RecipeGeneratedExchange.exactParked,a,b,x,y,
      RecipeGeneratedExchange.raisedFrame,RecipeBaseFactorMachine.keep,bits_length]
  obtain ⟨k',hk',he'⟩ := RecipeStockWordDrain.physical_drain w banks hbnd
  obtain ⟨i',hi',ei'⟩ := drain_lift p [(),()] [(),()] k' _ _ he'
  have h1 : Within (14*(w+1)) (.drain p [(),()] [(),()] (RecipeStockWordDrain.start banks))
      (.drain p [(),()] [(),()] ⟨14,fun _ => []⟩) := ⟨i',hi'.trans hk',ei'⟩
  have e1 : run 6 (.drain p [(),()] [(),()] ⟨14,fun _ => []⟩)=.done p := rfl
  have h2 := join (join (join h0 (one e0)) h1) (show Within 6 _ _ from ⟨6,le_rfl,e1⟩)
  have hk : RecipeGeneratedExchange.price w j m+1+14*(w+1)+6=price w j m := by unfold price; omega
  simpa only [hk,p,out] using h2

theorem physical_source_reset (L R j : ℕ) (hj : j+1≤L) (t : Word) (ht : t.length=W L R) (m : Fin 13) :
    let w := W L R
    Within (price w j m) (start (List.replicate j ()) t m)
      (.done ⟨List.replicate j (),t,bits w (exchangeCode j m.val).val⟩) := by
  obtain ⟨ha,hb⟩ := RecipeGeneratedExchange.source_factor_fits L R j hj
  exact physical_reset t ht m ha hb (exchangeWidth j m.val L R hj (by omega))

end Patience.Orders.Query.RecipeGeneratedExchangeReset
