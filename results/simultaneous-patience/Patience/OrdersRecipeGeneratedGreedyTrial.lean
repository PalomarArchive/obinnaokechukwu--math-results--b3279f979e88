module
public import Patience.OrdersRecipeGeneratedExchangeReset
public import Patience.OrdersRecipeGreedyTrialArithmetic

/-! # Actual physical trialPrepared on the real generated exchange
Generate exchange from unary j and physical width template and
retire its residue. Feed that exact word into the source two-product
comparison. Restore every needed caller bank for the next trial. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGeneratedGreedyTrial

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit

structure Kept where
  level : Tape
  template : Word
deriving DecidableEq, Repr

inductive Config
  | exchange (cap product suffix : Word) (c : RecipeGeneratedExchangeReset.Config)
  | trial (p : Kept) (c : RecipeGreedyTrialArithmetic.Config)
  | done (p : Kept) (cap product suffix : Word) (fits : Bool)

abbrev Control := RecipeGeneratedExchangeReset.Control ⊕ (RecipeGreedyTrialArithmetic.Control ⊕ Bool)

def control : Config → Control
  | .exchange _ _ _ c => .inl (RecipeGeneratedExchangeReset.control c)
  | .trial _ c => .inr (.inl (RecipeGreedyTrialArithmetic.control c))
  | .done _ _ _ _ b => .inr (.inr b)

def step : Config → Config
  | .exchange r c z (.done p) => .trial ⟨p.level,p.template⟩ (RecipeGreedyTrialArithmetic.start r c p.factor z)
  | .exchange r c z q => .exchange r c z (RecipeGeneratedExchangeReset.step q)
  | .trial p (.done r c z b) => .done p r c z b
  | .trial p c => .trial p (RecipeGreedyTrialArithmetic.step c)
  | q => q

def start (j : Tape) (t : Word) (m : Fin 13) (r c z : Word) : Config :=
  .exchange r c z (RecipeGeneratedExchangeReset.start j t m)

def result : Config → Option Bool
  | .done _ _ _ _ b => some b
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

theorem exchange_lift (r c z : Word) (k : ℕ) (a q : RecipeGeneratedExchangeReset.Config)
    (h : RecipeGeneratedExchangeReset.Within k a q) : Within k (.exchange r c z a) (.exchange r c z q) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.exchange r c z) RecipeGeneratedExchangeReset.run RecipeGeneratedExchangeReset.step
    (fun c => ∃ p, c=.done p) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨p,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) i a q he
  exact ⟨l,hl.trans hi,eq⟩

theorem trial_lift (p : Kept) (k : ℕ) (a q : RecipeGreedyTrialArithmetic.Config)
    (h : RecipeGreedyTrialArithmetic.Within k a q) : Within k (.trial p a) (.trial p q) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.trial p) RecipeGreedyTrialArithmetic.run RecipeGreedyTrialArithmetic.step
    (fun q => ∃ r c z b, q=.done r c z b) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro q ⟨r,c,z,b,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,rfl⟩)) i a q he
  exact ⟨l,hl.trans hi,eq⟩

def price (w j : ℕ) (m : Fin 13) := RecipeGeneratedExchangeReset.price w j m+
  RecipeGreedyTrialArithmetic.price w+2

theorem physical_trial {w R c z j : ℕ} (m : Fin 13) (t : Word) (ht : t.length=w)
    (hR : R<2^w) (hc : 0<c) (hz : 0<z) (ha : baseFactor j<2^w) (hb : raisedFactor j<2^w)
    (h : c*exchange j m.val*z<2^w) :
    Within (price w j m)
      (start (List.replicate j ()) t m (bits w R) (bits w c) (bits w z))
      (.done ⟨List.replicate j (),t⟩ (bits w R) (bits w c) (bits w z) (decide (c*exchange j m.val*z≤R))) := by
  let a := exchange j m.val
  have he : 0<a := by unfold a exchange baseFactor raisedFactor; positivity
  have ha' : (exchangeCode j m.val).val<2^w := by
    rw [exchangeCode_val]
    exact ((Nat.le_mul_of_pos_left a hc).trans (Nat.le_mul_of_pos_right (c*a) hz)).trans_lt h
  let p : Kept := ⟨List.replicate j (),t⟩
  let f : RecipeGeneratedExchangeReset.Keep := ⟨List.replicate j (),t,bits w a⟩
  let r := bits w R; let x := bits w c; let y := bits w z
  have h0 := RecipeGeneratedExchangeReset.physical_reset t ht m ha hb ha'
  rw [exchangeCode_val] at h0
  have H0 := exchange_lift r x y _ _ _ h0
  have e0 : step (.exchange r x y (.done f))=.trial p (RecipeGreedyTrialArithmetic.start r x (bits w a) y) := rfl
  have H1 := trial_lift p _ _ _ (RecipeGreedyTrialArithmetic.physical_trial_arithmetic hR hc he hz h)
  have e1 : step (.trial p (.done r x y (decide (c*a*z≤R))))=.done p r x y (decide (c*a*z≤R)) := rfl
  have H := join (join (join H0 (one e0)) H1) (one e1)
  have hp : RecipeGeneratedExchangeReset.price w j m+1+RecipeGreedyTrialArithmetic.price w+1=price w j m := by
    unfold price; omega
  simpa only [hp,start,p,r,x,y,a] using H

theorem physical_trialPrepared (L R c j z : ℕ) (m : Fin 13) (t : Word) (ht : t.length=W L R)
    (hc : 0<c) (hz : 0<z) (hj : j+1≤L) (h : c*baseFactor j^12*z≤R) :
    let w := W L R
    Within (price w j m)
      (start (List.replicate j ()) t m (bits w R) (bits w c) (bits w z))
      (.done ⟨List.replicate j (),t⟩ (bits w R) (bits w c) (bits w z) (trialPrepared L R c j z m.val).1) := by
  obtain ⟨ha,hb⟩ := RecipeGeneratedExchange.source_factor_fits L R j hj
  have hm : m.val≤12 := by omega
  have hfit := (candidate_width h m.val hm).trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (show inputLength R+12≤W L R by unfold W; omega))
  rw [(trialPrepared_spec L R c j z m.val hc hz hj hm h).1]
  exact physical_trial m t ht (capWidth L R) hc hz ha hb hfit

end Patience.Orders.Query.RecipeGeneratedGreedyTrial
