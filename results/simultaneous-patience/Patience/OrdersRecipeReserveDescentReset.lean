module
public import Patience.OrdersRecipeReserveNodeOwner

/-! # Actual complete left-node storage and physical restart
After the real pending operand is serialized, physically retire all
six owned width-bearing residual banks and the two seed-round tokens.
Return the original level and template and the real new stack. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeReserveDescentReset

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit
abbrev Stack := RecipeReserveReturnStack.Stack

structure Keep where
  level : Tape
  template : Word
  stack : Stack
deriving DecidableEq, Repr

inductive Config
  | compute (c : RecipeReserveNodePush.Config)
  | clean (p : Keep) (rounds : Tape) (a b c d e f : Word)
  | done (p : Keep)
deriving DecidableEq, Repr

abbrev Control := RecipeReserveNodePush.Control ⊕ Bool

def control : Config → Control
  | .compute c => .inl (RecipeReserveNodePush.control c)
  | .clean _ _ _ _ _ _ _ _ => .inr false
  | .done _ => .inr true

def step : Config → Config
  | .compute (.store ⟨⟨j,r,t⟩,a,⟨b,c,[],[]⟩,⟨d,e,[],[]⟩⟩ f ⟨.done,[],s⟩) =>
      .clean ⟨j,t,s⟩ r a b c d e f
  | .compute c => .compute (RecipeReserveNodePush.step c)
  | .clean p (()::r) a b c d e f => .clean p r a b c d e f
  | .clean p [] (_::a) b c d e f => .clean p [] a b c d e f
  | .clean p [] [] (_::b) c d e f => .clean p [] [] b c d e f
  | .clean p [] [] [] (_::c) d e f => .clean p [] [] [] c d e f
  | .clean p [] [] [] [] (_::d) e f => .clean p [] [] [] [] d e f
  | .clean p [] [] [] [] [] (_::e) f => .clean p [] [] [] [] [] e f
  | .clean p [] [] [] [] [] [] (_::f) => .clean p [] [] [] [] [] [] f
  | .clean p [] [] [] [] [] [] [] => .done p
  | .done p => .done p

def start (j : Tape) (t : Word) (s : Stack) : Config := .compute (RecipeReserveNodePush.start j t s)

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

theorem physical_clean (p : Keep) (r : Tape) (a b c d e f : Word) :
    run (r.length+a.length+b.length+c.length+d.length+e.length+f.length+1)
      (.clean p r a b c d e f)=.done p := by
  induction r with
  | cons u r ih =>
    rw [List.length_cons,show r.length+1+a.length+b.length+c.length+d.length+e.length+f.length+1=
      (r.length+a.length+b.length+c.length+d.length+e.length+f.length+1)+1 by omega]
    cases u
    exact ih
  | nil =>
    simp only [List.length_nil,Nat.zero_add]
    induction a with
    | cons u a ih =>
      rw [List.length_cons,show a.length+1+b.length+c.length+d.length+e.length+f.length+1=
        (a.length+b.length+c.length+d.length+e.length+f.length+1)+1 by omega]
      exact ih
    | nil =>
      simp only [List.length_nil,Nat.zero_add]
      induction b with
      | cons u b ih =>
        rw [List.length_cons,show b.length+1+c.length+d.length+e.length+f.length+1=
          (b.length+c.length+d.length+e.length+f.length+1)+1 by omega]
        exact ih
      | nil =>
        simp only [List.length_nil,Nat.zero_add]
        induction c with
        | cons u c ih =>
          rw [List.length_cons,show c.length+1+d.length+e.length+f.length+1=
            (c.length+d.length+e.length+f.length+1)+1 by omega]
          exact ih
        | nil =>
          simp only [List.length_nil,Nat.zero_add]
          induction d with
          | cons u d ih =>
            rw [List.length_cons,show d.length+1+e.length+f.length+1=
              (d.length+e.length+f.length+1)+1 by omega]
            exact ih
          | nil =>
            simp only [List.length_nil,Nat.zero_add]
            induction e with
            | cons u e ih =>
              rw [List.length_cons,show e.length+1+f.length+1=(e.length+f.length+1)+1 by omega]
              exact ih
            | nil =>
              simp only [List.length_nil,Nat.zero_add]
              induction f with
              | nil => rfl
              | cons u f ih => exact ih

theorem compute_lift (k : ℕ) (q z : RecipeReserveNodePush.Config) (h : RecipeReserveNodePush.run k q=z) :
    Within k (.compute q) (.compute z) := by
  let stop : RecipeReserveNodePush.Config → Prop := fun c =>
    ∃ j r t a b d e f g s,
      c=.store ⟨⟨j,r,t⟩,a,⟨b,d,[],[]⟩,⟨e,f,[],[]⟩⟩ g ⟨.done,[],s⟩
  refine lift Config.compute RecipeReserveNodePush.run RecipeReserveNodePush.step stop
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨j,r,t,a,b,d,e,f,g,s,rfl⟩
    rfl
  · intro c hc
    cases c with
    | compute s c => cases c <;> rfl
    | store fr g s =>
      rcases fr with ⟨⟨j,r,t⟩,a,⟨b,d,x,y⟩,⟨e,f,u,v⟩⟩
      rcases s with ⟨pc,i,s⟩
      cases i <;> cases pc
      all_goals cases x <;> try rfl
      all_goals cases y <;> try rfl
      all_goals cases u <;> try rfl
      all_goals cases v <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩)

def price (w j : ℕ) := RecipeReserveNodePush.price w j+6*w+4

theorem physical_descent_reset {w j : ℕ} (t : Word) (ht : t.length=w) (tail : Stack)
    (h : baseFactor j^12<2^w) :
    Within (price w j) (start (List.replicate j ()) t tail)
      (.done ⟨List.replicate j (),t,RecipeReserveReturnStack.frame (bits w (baseFactor j^12)) tail⟩) := by
  let f := RecipeReserveNodeOwner.archive w j t
  let st := RecipeReserveReturnStack.frame (bits w (baseFactor j^12)) tail
  let p : Keep := ⟨List.replicate j (),t,st⟩
  let x := 3^(2*j+3)
  obtain ⟨k,hk,he⟩ := RecipeReserveNodeOwner.physical_packed_banks t ht tail h
  obtain ⟨i,hi,ei⟩ := compute_lift k _ _ he
  have h0 : Within (RecipeReserveNodePush.price w j) (start (List.replicate j ()) t tail) _ :=
    ⟨i,hi.trans hk,ei⟩
  have e : step (.compute (.store f (bits w (baseFactor j)) ⟨.done,[],st⟩))=
      .clean p (List.replicate 2 ()) (bits w 3) (bits w x) (bits w 1) (bits w (x+1)) (bits w 4)
        (bits w (baseFactor j)) := rfl
  have hc := physical_clean p (List.replicate 2 ()) (bits w 3) (bits w x) (bits w 1)
    (bits w (x+1)) (bits w 4) (bits w (baseFactor j))
  simp only [bits_length,List.length_replicate] at hc
  have h2 : Within (2+w+w+w+w+w+w+1) _ _ := ⟨_,le_rfl,hc⟩
  have htick : RecipeReserveNodePush.price w j+1+(2+w+w+w+w+w+w+1)=price w j := by unfold price; omega
  simpa only [htick,p] using join (join h0 (one e)) h2

end Patience.Orders.Query.RecipeReserveDescentReset
