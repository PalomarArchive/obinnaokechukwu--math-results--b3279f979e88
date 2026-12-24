module
public import Patience.OrdersRecipeReserveLeafMachine
public import Patience.OrdersRecipeReserveReturnStack

/-! # Push an actual reserveCode left factor onto the return stack
The physically generated powered leaf moves directly into the finite
alphabet continuation stack. The existing pending frames are never
copied or examined by this stage. Other leaf banks stay in its
parked frame and are not reset. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeReserveNodePush

open Patience.Orders.Binary

abbrev Leaf := RecipeReserveLeafMachine.Config
abbrev Store := RecipeReserveReturnStack.Config
abbrev Stack := RecipeReserveReturnStack.Stack
abbrev Archive := RecipeReserveLeafMachine.Archive

inductive Config
  | compute (tail : Stack) (c : Leaf)
  | store (f : Archive) (base : List Bool) (c : Store)
deriving DecidableEq, Repr

abbrev Control := RecipeReserveLeafMachine.Control ⊕ RecipeReserveReturnStack.Phase

def control : Config → Control
  | .compute _ c => .inl (RecipeReserveLeafMachine.control c)
  | .store _ _ c => .inr c.pc

def step : Config → Config
  | .compute tail (.power f (.done a b)) => .store f a ⟨.mark,b,tail⟩
  | .compute tail c => .compute tail (RecipeReserveLeafMachine.step c)
  | .store f a c => .store f a (RecipeReserveReturnStack.step c)

def start (j : List Unit) (t : List Bool) (tail : Stack) : Config :=
  .compute tail (RecipeReserveLeafMachine.start j t)

def result : Config → Option Stack
  | .store _ _ ⟨.done,[],s⟩ => some s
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

theorem compute_lift (tail : Stack) (k : ℕ) (q z : Leaf)
    (h : RecipeReserveLeafMachine.run k q=z) : Within k (.compute tail q) (.compute tail z) := by
  refine lift (.compute tail) RecipeReserveLeafMachine.run RecipeReserveLeafMachine.step
    (fun c => ∃ f a b, c=.power f (.done a b)) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨f,a,b,rfl⟩
    rfl
  · intro c hc
    cases c with
    | power f c => cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)
    | _ => rfl

theorem store_run (k : ℕ) (f : Archive) (a : List Bool) (c : Store) :
    run k (.store f a c)=.store f a (RecipeReserveReturnStack.run k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih _

private theorem leaf_output (q : Leaf) (y : List Bool) (h : RecipeReserveLeafMachine.result q=some y) :
    ∃ f a, q=.power f (.done a y) := by
  cases q with
  | power f c =>
    cases c with
    | done a b =>
      have h' : b=y := Option.some.inj h
      subst b
      exact ⟨f,a,rfl⟩
    | _ => cases h
  | _ => cases h

def price (w j : ℕ) := RecipeReserveLeafMachine.price w j+2*w+3

theorem physical_node_push {w j : ℕ} (t : List Bool) (ht : t.length=w) (tail : Stack)
    (h : baseFactor j^12<2^w) :
    ∃ k≤price w j, ∃ f a,
    run k (start (List.replicate j ()) t tail)=
      .store f a ⟨.done,[],RecipeReserveReturnStack.frame (bits w (baseFactor j^12)) tail⟩ := by
  let y := bits w (baseFactor j^12)
  obtain ⟨k,hk,hy⟩ := RecipeReserveLeafMachine.physical_reserve_leaf t ht h
  let q := RecipeReserveLeafMachine.start (List.replicate j ()) t
  obtain ⟨f,a,hq⟩ := leaf_output (RecipeReserveLeafMachine.run k q) y hy
  obtain ⟨k',hk',eh⟩ := compute_lift tail k q _ hq
  have h1 : step (.compute tail (.power f (.done a y)))=.store f a ⟨.mark,y,tail⟩ := rfl
  obtain ⟨i,hi,ei⟩ := join
    (show Within (RecipeReserveLeafMachine.price w j) (start (List.replicate j ()) t tail) _
      from ⟨k',hk'.trans hk,eh⟩) (one h1)
  have hp := RecipeReserveReturnStack.physical_push y tail
  simp only [y,bits_length] at hp
  exact ⟨i+(2*w+2),by unfold price; omega,f,a,by rw [run_add,ei,store_run,hp]⟩

theorem physical_source_node_push {w j : ℕ} (t : List Bool) (ht : t.length=w) (tail : Stack)
    (h : baseFactor j^12<2^w) :
    ∃ k≤price w j, result (run k (start (List.replicate j ()) t tail))=
      some (RecipeReserveReturnStack.frame (bits w (Positive.power (baseCode j) 12).val) tail) := by
  obtain ⟨k,hk,f,a,he⟩ := physical_node_push t ht tail h
  refine ⟨k,hk,?_⟩
  simp only [he,result,Positive.val,baseCode_val]

end Patience.Orders.Query.RecipeReserveNodePush
