module
public import Patience.OrdersRecipeBaseFactorMachine

/-! # Actual powered leaf of the existing reserveCode
Produce baseFactor j, then use twelve finite-control physical unary
pushes followed by the source binary power. The earlier base output
moves into the power child and is not duplicated in the parked frame.
No rounded or externally supplied base factor is used. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeReserveLeafMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit

structure Archive where
  held : RecipeBaseFactorMachine.Held
  three : Word
  incr : RecipeBaseFactorMachine.Kept
  product : RecipeBaseFactorMachine.Kept
deriving DecidableEq, Repr

inductive Config
  | base (c : RecipeBaseFactorMachine.Config)
  | seed (left : Fin 13) (a : Word) (f : Archive) (u : Tape)
  | power (f : Archive) (c : RecipePowerMachine.Config)
deriving DecidableEq, Repr

abbrev Control := RecipeBaseFactorMachine.Control ⊕ (Fin 13 ⊕ RecipePowerMachine.Control)

def control : Config → Control
  | .base c => .inl (RecipeBaseFactorMachine.control c)
  | .seed i _ _ _ => .inr (.inl i)
  | .power _ c => .inr (.inr (RecipePowerMachine.control c))

def step : Config → Config
  | .base (.done p b a r) => .seed 12 r.out ⟨p,b,a,RecipeBaseFactorMachine.keep r⟩ []
  | .base c => .base (RecipeBaseFactorMachine.step c)
  | .seed i a f u =>
    if h : i.val=0 then .power f (RecipePowerMachine.start u a)
    else .seed ⟨i.val-1,by omega⟩ a f (()::u)
  | .power f c => .power f (RecipePowerMachine.step c)

def start (i : Tape) (t : Word) : Config := .base (.seed0 i t)

def result : Config → Option Word
  | .power _ (.done _ y) => some y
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

theorem base_lift (k : ℕ) (q z : RecipeBaseFactorMachine.Config)
    (h : RecipeBaseFactorMachine.run k q=z) : Within k (.base q) (.base z) := by
  refine lift Config.base RecipeBaseFactorMachine.run RecipeBaseFactorMachine.step
    (fun c => ∃ p b a r, c=.done p b a r) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨p,b,a,r,rfl⟩
    rfl
  · intro c hc
    cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,rfl⟩)

private theorem base_output (q : RecipeBaseFactorMachine.Config) (y : Word)
    (h : RecipeBaseFactorMachine.result q=some y) :
    ∃ p b i r, q=.done p b i r ∧ r.out=y := by
  cases q with
  | done p b i r => exact ⟨p,b,i,r,rfl,Option.some.inj h⟩
  | _ => cases h

theorem actual_twelve_pushes (a : Word) (f : Archive) :
    run 13 (.seed 12 a f [])=.power f (RecipePowerMachine.start (List.replicate 12 ()) a) := rfl

theorem power_run (k : ℕ) (f : Archive) (c : RecipePowerMachine.Config) :
    run k (.power f c)=.power f (RecipePowerMachine.run k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih _

def price (w j : ℕ) := RecipeBaseFactorMachine.price w j+14+RecipePowerMachine.price w 12

theorem physical_reserve_leaf {w j : ℕ} (t : Word) (ht : t.length=w)
    (h : baseFactor j^12<2^w) :
    ∃ k≤price w j, result (run k (start (List.replicate j ()) t))=
      some (bits w (baseFactor j^12)) := by
  let a := baseFactor j
  have ha : 0<a := by unfold a baseFactor; positivity
  have hfit : a<2^w := (Nat.le_self_pow (by decide : 12≠0) a).trans_lt h
  obtain ⟨k,hk,he⟩ := RecipeBaseFactorMachine.physical_baseFactor t ht hfit
  let q := RecipeBaseFactorMachine.run k (.seed0 (List.replicate j ()) t)
  have hx : RecipeBaseFactorMachine.result q=some (bits w a) := he
  obtain ⟨p,b,i,r,eq,hr⟩ := base_output q _ hx
  have hb : Within (RecipeBaseFactorMachine.price w j)
      (start (List.replicate j ()) t) (.base (.done p b i r)) := by
    obtain ⟨i,hi,e⟩ := base_lift k (.seed0 (List.replicate j ()) t) _ eq
    exact ⟨i,hi.trans hk,e⟩
  let f : Archive := ⟨p,b,i,RecipeBaseFactorMachine.keep r⟩
  have hs : step (.base (.done p b i r))=.seed 12 (bits w a) f [] := by rw [←hr]; rfl
  have hc : Within 13 (.seed 12 (bits w a) f [])
      (.power f (RecipePowerMachine.start (List.replicate 12 ()) (bits w a))) :=
    ⟨13,le_rfl,actual_twelve_pushes _ _⟩
  have hp := RecipePowerMachine.physical_powW (n := 12) hfit ha h
  rw [powW_spec w a 12 ha hfit h] at hp
  obtain ⟨x,hx,ef⟩ := hp
  obtain ⟨l,hl,el⟩ := join (join hb (one hs)) hc
  refine ⟨l+x,?_,?_⟩
  · unfold price; omega
  · rw [run_add,el,power_run,ef]
    rfl

theorem physical_reserveCode_leaf {w j : ℕ} (t : Word) (ht : t.length=w)
    (h : baseFactor j^12<2^w) :
    ∃ k≤price w j, result (run k (start (List.replicate j ()) t))=
      some (bits w (Positive.power (baseCode j) 12).val) := by
  simpa only [Positive.val,baseCode_val] using physical_reserve_leaf t ht h

end Patience.Orders.Query.RecipeReserveLeafMachine
