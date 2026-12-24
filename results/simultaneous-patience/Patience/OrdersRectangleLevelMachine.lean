module
public import Patience.OrdersRecipeLevelsFromLengthMachine
public import Patience.OrdersRectangleRecipeInputMachine

/-! # Raw rectangle through exact source candidate-level computation
The normalized cap's actual physical length tape becomes the source
buildLevels input at one mode switch. The normalized binary cap,
its original padded owner, and all other live rectangle banks stay
parked. The fixed manuscript parameter A+1 is a physical unary input.
-/
@[expose] public section
namespace Patience.Orders.Query.RectangleLevelMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Raw := RectangleRecipeInputMachine.Config
abbrev Levels := RecipeLevelsFromLengthMachine.Config

structure Held where
  raw : RectangleRecipeInputMachine.Parked
  paddedCap : Word
  cap : Word
deriving DecidableEq, Repr

inductive Config
  | raw (exponent : List Unit) (c : Raw)
  | levels (p : Held) (c : Levels)
deriving DecidableEq, Repr

abbrev Control := RectangleRecipeInputMachine.Control ⊕ RecipeLevelsFromLengthMachine.Control

def control : Config → Control
  | .raw _ c => .inl (RectangleRecipeInputMachine.control c)
  | .levels _ c => .inr (RecipeLevelsFromLengthMachine.control c)

def step : Config → Config
  | .raw exp c =>
    match c with
    | .normalize p ⟨.done,⟨.done,padded,[],[]⟩,width,cap⟩ =>
      .levels ⟨p,padded,cap⟩ (RecipeLevelsFromLengthMachine.start width exp)
    | _ => .raw exp (RectangleRecipeInputMachine.step c)
  | .levels p c => .levels p (RecipeLevelsFromLengthMachine.step c)

def start (exp : List Unit) (w m n rank q i j : ℕ) : Config :=
  .raw exp (RectangleRecipeInputMachine.start w m n rank q i j)

def result (c : Config) : Option (Word × Word) :=
  match c with
  | .levels p c => (RecipeLevelsFromLengthMachine.result c).map (fun x => (p.cap,x))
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

def rawDone (c : Raw) : Prop := ∃ p c', c=.normalize p c' ∧ c'.pc=.done

theorem raw_stable (c : Raw) (h : rawDone c) (n : ℕ) :
    RectangleRecipeInputMachine.run n c=c := by
  obtain ⟨p,b,rfl,h⟩ := h
  induction n with
  | zero => rfl
  | succ n ih => simpa only [RectangleRecipeInputMachine.run,RectangleRecipeInputMachine.step,
      RecipeLengthMachine.step,h] using ih

theorem raw_lift (exp : List Unit) (n : ℕ) (q z : Raw)
    (e : RectangleRecipeInputMachine.run n q=z) : Within n (.raw exp q) (.raw exp z) := by
  induction n generalizing q with
  | zero =>
    change q=z at e
    subst z
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    classical
    by_cases hd : rawDone q
    · rw [raw_stable _ hd] at e
      subst z
      exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨k,hk,he⟩ := ih (RectangleRecipeInputMachine.step q) e
      have h : step (.raw exp q)=.raw exp (RectangleRecipeInputMachine.step q) := by
        cases q with
        | cap _ => rfl
        | normalize p c =>
          rcases c with ⟨pc,u,b,x⟩
          cases pc <;> first | rfl | exact False.elim (hd ⟨_,_,rfl,rfl⟩)
      exact ⟨k+1,by omega,by simpa only [run,h] using he⟩

theorem levels_run (n : ℕ) (p : Held) (c : Levels) :
    run n (.levels p c)=.levels p (RecipeLevelsFromLengthMachine.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

def price (A w ell : ℕ) :=
  RectangleRecipeInputMachine.price w+1+RecipeLevelsFromLengthMachine.price A ell

theorem physical_raw_level {A w m n rank q i j : ℕ}
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    let R := Query.cap (min m n-rank+1)
    let ell := inputLength R
    ∃ k≤price A w ell,
      result (run k (start (List.replicate (A+1) ()) w m n rank q i j))=
        some (bits ell R,bits (initWidth A ell) (buildLevels A ell).1) := by
  let R := Query.cap (min m n-rank+1)
  let ell := inputLength R
  let exp := List.replicate (A+1) ()
  obtain ⟨k,hk,p,e⟩ := RectangleRecipeInputMachine.raw_recipe_input (q := q) hm hn hk hi hj hL
  obtain ⟨k',hk',e'⟩ := raw_lift exp k _ _ e
  let held : Held := ⟨p,bits (w+8) R,bits ell R⟩
  have hh : step (.raw exp (.normalize p
      ⟨.done,⟨.done,bits (w+8) R,[],[]⟩,List.replicate ell (),bits ell R⟩))=
    .levels held (RecipeLevelsFromLengthMachine.start (List.replicate ell ()) exp) := rfl
  have h : Within (RectangleRecipeInputMachine.price w+1)
      (start exp w m n rank q i j) (.levels held (RecipeLevelsFromLengthMachine.start (List.replicate ell ()) exp)) :=
    join ⟨k',hk'.trans hk,e'⟩ (one hh)
  obtain ⟨j',hj',eu⟩ := h
  obtain ⟨l,hl,ee⟩ := RecipeLevelsFromLengthMachine.physical_raw_buildLevels A ell (Nat.succ_pos _)
  exact ⟨j'+l,Nat.add_le_add hj' hl,by rw [run_add,eu,levels_run]; simp only [result,exp,ee,Option.map_some,held]; rfl⟩

end Patience.Orders.Query.RectangleLevelMachine
