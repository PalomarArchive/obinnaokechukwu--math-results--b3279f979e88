module
public import Patience.OrdersRecipeReserveUnwind

/-! # Physically clean a completed reserve multiplication for reuse
The actual unwind endpoint keeps the original operand owners. This
wrapper consumes them one bit per transition and retains only the
current result and the still-pending source continuation stack. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeReserveUnwindReset

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Stack := RecipeReserveReturnStack.Stack
abbrev Unwind := RecipeReserveUnwind.Config

inductive Config
  | unwind (c : Unwind)
  | clear (left right out : Word) (tail : Stack)
  | done (out : Word) (tail : Stack)
deriving DecidableEq, Repr

abbrev Control := RecipeReserveUnwind.Control ⊕ Bool

def control : Config → Control
  | .unwind c => .inl (RecipeReserveUnwind.control c)
  | .clear _ _ _ _ => .inr false
  | .done _ _ => .inr true

def step : Config → Config
  | .unwind (.done a b out tail) => .clear a b out tail
  | .unwind c => .unwind (RecipeReserveUnwind.step c)
  | .clear (_::a) b out tail => .clear a b out tail
  | .clear [] (_::b) out tail => .clear [] b out tail
  | .clear [] [] out tail => .done out tail
  | .done out tail => .done out tail

def start (tail : Stack) (a : Word) : Config := .unwind (RecipeReserveUnwind.start tail a)

def result : Config → Option (Word × Stack)
  | .done out tail => some (out,tail)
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

theorem physical_clear (a b out : Word) (tail : Stack) :
    run (a.length+b.length+1) (.clear a b out tail)=.done out tail := by
  induction a with
  | nil =>
    simp only [List.length_nil,Nat.zero_add]
    induction b with
    | nil => rfl
    | cons x b ih => exact ih
  | cons x a ih =>
    rw [List.length_cons,show a.length+1+b.length+1=(a.length+b.length+1)+1 by omega]
    exact ih

theorem unwind_lift (n : ℕ) (q z : Unwind) (h : RecipeReserveUnwind.Within n q z) :
    Within n (.unwind q) (.unwind z) := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨i,hi,ei⟩ := lift Config.unwind RecipeReserveUnwind.run RecipeReserveUnwind.step
    (fun c => ∃ a b out t, c=.done a b out t) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨a,b,o,t,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,rfl⟩)) k q z he
  exact ⟨i,hi.trans hk,ei⟩

def price (w : ℕ) := RecipeReserveUnwind.price w+2*w+2

theorem physical_unwind_reset {w x y : ℕ} (tail : Stack) (hx : x<2^w) (hy : y<2^w) (hxy : x*y<2^w) :
    Within (price w)
      (start (RecipeReserveReturnStack.frame (bits w x) tail) (bits w y))
      (.done (bits w (x*y)) tail) := by
  let a := bits w x
  let b := bits w y
  let out := bits w (x*y)
  have h0 := unwind_lift _ _ _ (RecipeReserveUnwind.physical_unwind tail hx hy hxy)
  have e : step (.unwind (.done a b out tail))=.clear a b out tail := rfl
  have hc := physical_clear a b out tail
  simp only [a,b,bits_length] at hc
  have h1 : Within (w+w+1) (.clear a b out tail) (.done out tail) := ⟨_,le_rfl,hc⟩
  have ht : RecipeReserveUnwind.price w+1+(w+w+1)=price w := by unfold price; omega
  simpa only [ht,start,a,b,out] using join (join h0 (one e)) h1

end Patience.Orders.Query.RecipeReserveUnwindReset
