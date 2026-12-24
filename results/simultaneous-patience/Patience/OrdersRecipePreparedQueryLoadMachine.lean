module
public import Patience.OrdersRecipeTourRecordsMachine
public import Patience.OrdersRecipePhysicalResize

/-! # Exact physical Tour record to prepared tensor-query input
Normalize both stored record words to the factor-machine width with the actual
preserving template scan. The same restored width template is handed from the
row resize to the column resize. Then named record and prepared tape banks
move into the literal existing TensorPreparedTrace.load state. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePreparedQueryLoadMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Tape := PreparedTapeCopiesMachine.Tape
abbrev Read := RecipeTourFirstReadMachine.Read
abbrev Resize := RecipePhysicalResize.Config
abbrev Head := TensorStreamHeadMachine.Config

inductive Config
  | row (t : Tape) (column : Word) (c : Resize)
  | column (t : Tape) (row : Word) (c : Resize)
  | done (template : Word) (q : Head)
deriving DecidableEq, Repr

abbrev Control := (Bool × RecipePhysicalResize.Phase) ⊕ Unit

def control : Config → Control
  | .row _ _ c => .inl (true,c.pc)
  | .column _ _ c => .inl (false,c.pc)
  | .done .. => .inr ()

def step : Config → Config
  | .row t j ⟨.done,z,[],[],[],i⟩ => .column t i (RecipePhysicalResize.start z j)
  | .row t j c => .row t j (RecipePhysicalResize.step c)
  | .column t i ⟨.done,z,[],[],[],j⟩ => .done z (.load true i j (TensorStreamMachine.start t))
  | .column t i c => .column t i (RecipePhysicalResize.step c)
  | q => q

def start (t : Tape) (template : Word) (a : Read) : Config :=
  .row t a.column (RecipePhysicalResize.start template a.row)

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

theorem resize_lift (f : Resize → Config)
    (drive : ∀ c, (¬∃ z a, c=⟨.done,z,[],[],[],a⟩) → step (f c)=f (RecipePhysicalResize.step c))
    {n : ℕ} {x z : Resize} (h : RecipePhysicalResize.run n x=z) : Within n (f x) (f z) :=
  lift f RecipePhysicalResize.run RecipePhysicalResize.step
    (fun c => ∃ z a, c=⟨.done,z,[],[],[],a⟩) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨z,a,rfl⟩;rfl) drive n x z h

def price (u w : ℕ) : ℕ := 2*u+16*w+10

theorem physical_load {u w i j : ℕ} (t : Tape) (z : Word) (hz : z.length=w)
    (hi : i<2^u) (hj : j<2^u) :
    Within (price u w) (start t z ⟨bits u i,bits u j⟩)
      (.done z (.load true (bits w i) (bits w j) (TensorStreamMachine.start t))) := by
  obtain ⟨ti,hti,hi'⟩ := RecipePhysicalResize.physical_resize_bits z hz hi
  obtain ⟨tj,htj,hj'⟩ := RecipePhysicalResize.physical_resize_bits z hz hj
  have H0 := resize_lift (.row t (bits u j)) (by
    intro c hc; rcases c with ⟨p,a,b,d,e,f⟩
    cases p <;> try rfl
    cases b <;> cases d <;> cases e <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) hi'
  have E0 : step (.row t (bits u j) ⟨.done,z,[],[],[],bits w i⟩)=
      .column t (bits w i) (RecipePhysicalResize.start z (bits u j)) := rfl
  have H1 := resize_lift (.column t (bits w i)) (by
    intro c hc; rcases c with ⟨p,a,b,d,e,f⟩
    cases p <;> try rfl
    cases b <;> cases d <;> cases e <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) hj'
  have E1 : step (.column t (bits w i) ⟨.done,z,[],[],[],bits w j⟩)=
      .done z (.load true (bits w i) (bits w j) (TensorStreamMachine.start t)) := rfl
  refine widen ?_ (join (join (join H0 (one E0)) H1) (one E1))
  unfold RecipePhysicalResize.price at hti htj
  unfold price
  omega

theorem physical_prepared_load {u w i j : ℕ} (fs : List Factor) (z : Word) (hz : z.length=w)
    (hi : i<2^u) (hj : j<2^u) :
    Within (price u w) (start (TensorStreamMachine.prepared w fs) z ⟨bits u i,bits u j⟩)
      (.done z (TensorPreparedTrace.load w true fs i j)) :=
  physical_load _ _ hz hi hj

end Patience.Orders.Query.RecipePreparedQueryLoadMachine
