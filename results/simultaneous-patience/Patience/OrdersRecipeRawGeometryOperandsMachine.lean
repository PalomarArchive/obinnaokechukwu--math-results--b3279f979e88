module
public import Patience.OrdersRectanglePreparedGeometryFrame

/-! # Physical raw geometry operands from the retained rectangle owner
Re-select min(m,n) via the actual preserving bit comparison and normalize
the chosen order from its prepared recipe width to the original dimension
width by the actual preserving width-template scan. No dimension return,
order conversion or source index is assumed to be a free read. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeRawGeometryOperandsMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Compare := PreservedCompareMachine.Config
abbrev Resize := RecipePhysicalResize.Config

structure Coordinates where
  row : Word
  column : Word
deriving DecidableEq, Repr

structure Output where
  size : Word
  other : Word
  order : Word
  quantum : Word
  indices : Coordinates
deriving DecidableEq, Repr

inductive Config
  | compare (r q : Word) (a : Coordinates) (c : Compare)
  | resize (s o : Word) (a : Coordinates) (c : Resize)
  | done (a : Output)
deriving DecidableEq, Repr

abbrev Control := PreservedCompareMachine.Phase ⊕ (RecipePhysicalResize.Phase ⊕ Unit)

def control : Config → Control
  | .compare _ _ _ c => .inl c.pc
  | .resize _ _ _ c => .inr (.inl c.pc)
  | .done _ => .inr (.inr ())

def step : Config → Config
  | .compare r q a ⟨.done true,m,n,[],[]⟩ => .resize n m a (RecipePhysicalResize.start q r)
  | .compare r q a ⟨.done false,m,n,[],[]⟩ => .resize m n a (RecipePhysicalResize.start q r)
  | .compare r q a c => .compare r q a (PreservedCompareMachine.step c)
  | .resize s o a ⟨.done,q,[],[],[],r⟩ => .done ⟨s,o,r,q,a⟩
  | .resize s o a c => .resize s o a (RecipePhysicalResize.step c)
  | z => z

def start (m n r q i j : Word) : Config := .compare r q ⟨i,j⟩ (PreservedCompareMachine.start m n)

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

theorem widen {n m : ℕ} {a z : Config} (hn : n≤m) (h : Within n a z) : Within m a z := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk.trans hn,he⟩

theorem compare_lift (r q : Word) (a : Coordinates) {n : ℕ} {x z : Compare}
    (h : PreservedCompareMachine.run n x=z) : Within n (.compare r q a x) (.compare r q a z) :=
  lift (.compare r q a) PreservedCompareMachine.run PreservedCompareMachine.step
    (fun c => ∃ b m n, c=⟨.done b,m,n,[],[]⟩) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨b,m,n,rfl⟩;rfl)
    (by intro c hc; rcases c with ⟨p,a,b,x,y⟩; cases p <;> try rfl
        rename_i k
        cases k <;> cases x <;> cases y <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)) n x z h

theorem resize_lift (s o : Word) (a : Coordinates) {n : ℕ} {x z : Resize}
    (h : RecipePhysicalResize.run n x=z) : Within n (.resize s o a x) (.resize s o a z) :=
  lift (.resize s o a) RecipePhysicalResize.run RecipePhysicalResize.step
    (fun c => ∃ q r, c=⟨.done,q,[],[],[],r⟩) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨q,r,rfl⟩;rfl)
    (by intro c hc; rcases c with ⟨p,a,b,d,e,f⟩; cases p <;> try rfl
        cases b <;> cases d <;> cases e <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) n x z h

def price (u w : ℕ) : ℕ := w+16*u+9

theorem physical_operands {u w m n r : ℕ} (hm : m<2^u) (hn : n<2^u) (hr : r<2^w)
    (q : Word) (hq : q.length=u) (i j : Word) :
    Within (price u w) (start (bits u m) (bits u n) (bits w r) q i j)
      (.done ⟨bits u (min m n),bits u (max m n),bits u r,q,⟨i,j⟩⟩) := by
  let a : Coordinates := ⟨i,j⟩
  let o := bits w r
  let s := bits u (min m n)
  let t := bits u (max m n)
  let x := bits u m
  let y := bits u n
  let b := (conditional u m n).1.2
  have H0 := compare_lift o q a (PreservedCompareMachine.physical_conditional u m n)
  have E : step (.compare o q a ⟨.done b,x,y,[],[]⟩)=.resize s t a (RecipePhysicalResize.start q o) := by
    by_cases h : n≤m
    · simp [step,b,conditional_spec hm hn,h,s,t,x,y]
    · have hh : m≤n := by omega
      simp [step,b,conditional_spec hm hn,h,s,t,x,y,min_eq_left hh,max_eq_right hh]
  obtain ⟨k,hk,h⟩ := RecipePhysicalResize.physical_resize_bits q hq hr
  have H1 := resize_lift s t a h
  have E' : step (.resize s t a ⟨.done,q,[],[],[],bits u r⟩)=.done ⟨s,t,bits u r,q,a⟩ := rfl
  exact widen (by unfold price PreservedCompareMachine.price; unfold RecipePhysicalResize.price at hk; omega)
    (join (join (join H0 (one E)) H1) (one E'))

end Patience.Orders.Query.RecipeRawGeometryOperandsMachine
