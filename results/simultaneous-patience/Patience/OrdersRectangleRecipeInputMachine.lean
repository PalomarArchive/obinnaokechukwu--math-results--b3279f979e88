module
public import Patience.OrdersRectangleCapMachine
public import Patience.OrdersRecipeLengthMachine

/-! # Actual raw rectangle-to-recipe-input handoff
The computed cap bank enters the verified normalization scan without
being recomputed or copied in the mode switch. Old dimensions, rank,
coordinates, payoff and arithmetic residuals stay on actual held banks.
-/
@[expose] public section
namespace Patience.Orders.Query.RectangleRecipeInputMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Rect := RectangleCapMachine.Config
abbrev Length := RecipeLengthMachine.Config

structure Parked where
  dims : RectangleRawSimpleMachine.Dimensions
  i : Word
  j : Word
  q : Word
  span : RectangleCapMachine.Retained
  capPast : CapMachine.AfterSqrt
  capMinus : CapMachine.Kept
  capFinal : CapMachine.Kept
deriving DecidableEq, Repr

inductive Config
  | cap (c : Rect)
  | normalize (p : Parked) (c : Length)
deriving DecidableEq, Repr

abbrev Control := RectangleCapMachine.Control ⊕ RecipeLengthMachine.Control

def control : Config → Control
  | .cap c => .inl (RectangleCapMachine.control c)
  | .normalize _ c => .inr (RecipeLengthMachine.control c)

def step : Config → Config
  | .cap c =>
    match c with
    | .cap d i j q s (.done p m r) =>
      .normalize ⟨d,i,j,q,s,p,m,CapMachine.keep r⟩ (RecipeLengthMachine.start r.out)
    | _ => .cap (RectangleCapMachine.step c)
  | .normalize p c => .normalize p (RecipeLengthMachine.step c)

def start (w m n rank q i j : ℕ) : Config := .cap (RectangleCapMachine.start w m n rank q i j)

def result : Config → Option (Word × List Unit)
  | .normalize _ ⟨.done,_,n,x⟩ => some (x,n)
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

def capDone (c : Rect) : Prop := ∃ d i j q s p m r, c=.cap d i j q s (.done p m r)

theorem cap_stable (c : Rect) (h : capDone c) (n : ℕ) :
    RectangleCapMachine.run n c=c := by
  obtain ⟨d,i,j,q,s,p,m,r,e⟩ := h
  subst c
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem cap_lift (n : ℕ) (q z : Rect) (e : RectangleCapMachine.run n q=z) :
    Within n (.cap q) (.cap z) := by
  induction n generalizing q with
  | zero =>
    change q=z at e
    subst z
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    classical
    by_cases h : capDone q
    · rw [cap_stable _ h] at e
      subst z
      exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨k,hk,he⟩ := ih (RectangleCapMachine.step q) e
      have hs : step (.cap q)=.cap (RectangleCapMachine.step q) := by
        cases q with
        | raw _ => rfl
        | cap d i j q s c =>
          cases c <;> first | rfl | exact False.elim (h ⟨_,_,_,_,_,_,_,_,rfl⟩)
      exact ⟨k+1,by omega,by simpa only [run,hs] using he⟩

theorem normalize_run (n : ℕ) (p : Parked) (c : Length) :
    run n (.normalize p c)=.normalize p (RecipeLengthMachine.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

def price (w : ℕ) := RectangleCapMachine.price w+1+(8*(w+8)+6)

theorem cap_result_fits {w T : ℕ} (hT : T<2^(w+5)) : Query.cap T<2^(w+8) := by
  have hp : 0<2^(w+5) := by positivity
  have hw : 2^(w+8)=2^(w+5)*8 := by
    rw [show w+8=w+5+3 by omega,pow_add]; rfl
  have h : 4*(T-3)+1<2^(w+8) := by rw [hw]; omega
  exact ((Nat.div_le_self ..).trans (Nat.sub_le ..)).trans_lt
    ((Nat.sqrt_le_self _).trans_lt h)

theorem raw_recipe_input {w m n rank q i j : ℕ}
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    let R := Query.cap (min m n-rank+1)
    let ell := inputLength R
    ∃ k≤price w, ∃ p,
      run k (start w m n rank q i j)=
        .normalize p ⟨.done,⟨.done,bits (w+8) R,[],[]⟩,List.replicate ell (),bits ell R⟩ := by
  let T := min m n-rank+1
  let R := Query.cap T
  let ell := inputLength R
  let ds := RectangleRawSimpleMachine.dim w m n rank
  let old := RectangleCapMachine.keep (RectangleRawSimpleMachine.spanData w (min m n) rank)
  have hN : min m n<2^w := (min_le_left _ _).trans_lt hm
  have hp : 0<2^w := by positivity
  have hpow : 2^(w+5)=2^w*32 := by rw [pow_add]; rfl
  have hT : T<2^(w+5) := by change min m n-rank+1<2^(w+5); rw [hpow]; omega
  have hR : R<2^(w+8) := cap_result_fits hT
  obtain ⟨k,hk,z,m',r,hz,hr⟩ := RectangleCapMachine.large_cap_boundary (q := q) hm hn hk hi hj hL
  obtain ⟨k',hk',e⟩ := cap_lift k _ _ hz
  let p : Parked := ⟨ds,bits w i,bits w j,bits w q,old,z,m',CapMachine.keep r⟩
  have h0 : step (.cap (.cap ds (bits w i) (bits w j) (bits w q) old (.done z m' r)))=
      .normalize p (RecipeLengthMachine.start (bits (w+8) R)) := by
    change Config.normalize p (RecipeLengthMachine.start r.out)=_
    rw [hr]
  obtain ⟨l,hl,he⟩ := RecipeLengthMachine.physical_length hR
  have h1 : run l (.normalize p (RecipeLengthMachine.start (bits (w+8) R)))=
    .normalize p ⟨.done,⟨.done,bits (w+8) R,[],[]⟩,List.replicate ell (),bits ell R⟩ := by
    rw [normalize_run,he]
  obtain ⟨ticks,ht,e'⟩ :=
    join (join (show Within (RectangleCapMachine.price w) _ _ from ⟨k',hk'.trans hk,e⟩) (one h0))
      (show Within (8*(w+8)+6) _ _ from ⟨l,hl,h1⟩)
  exact ⟨ticks,ht,p,e'⟩

theorem physical_recipe_input {w m n rank q i j : ℕ}
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    let R := Query.cap (min m n-rank+1)
    let ell := inputLength R
    ∃ k≤price w, result (run k (start w m n rank q i j))=
      some (bits ell R,List.replicate ell ()) := by
  obtain ⟨k,hk,p,h⟩ := raw_recipe_input (q := q) hm hn hk hi hj hL
  exact ⟨k,hk,by rw [h]; rfl⟩

end Patience.Orders.Query.RectangleRecipeInputMachine
