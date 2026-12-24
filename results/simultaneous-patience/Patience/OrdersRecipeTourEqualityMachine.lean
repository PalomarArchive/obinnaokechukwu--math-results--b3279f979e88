module
public import Patience.OrdersRecipeLabelMachine
public import Patience.OrdersCostTourAddress

/-! # Physical eqRun over the actual two directional conditional tests
The first child physically restores its inputs before relinquishing them to
the second child in reversed roles. The original selected differences are
distinct retained scratch banks; a finite Boolean AND produces the result. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourEqualityMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Cond := RecipePairConditional.Config

structure Output where
  left : Word
  right : Word
  firstTrial : Word
  secondTrial : Word
  equal : Bool
deriving DecidableEq, Repr

inductive Config
  | forward (c : Cond)
  | reverse (a : Word) (f : Bool) (c : Cond)
  | done (r : Output)
deriving DecidableEq, Repr

abbrev Control := RecipePairConditional.Control ⊕
  ((Bool × RecipePairConditional.Control) ⊕ Bool)

def control : Config → Control
  | .forward c => .inl (RecipePairConditional.control c)
  | .reverse _ b c => .inr (.inl (b,RecipePairConditional.control c))
  | .done r => .inr (.inr r.equal)

def step : Config → Config
  | .forward (.done r) => .reverse r.difference r.ge (RecipePairConditional.start r.right r.left)
  | .forward c => .forward (RecipePairConditional.step c)
  | .reverse a f (.done r) => .done ⟨r.right,r.left,a,r.difference,f && r.ge⟩
  | .reverse a f c => .reverse a f (RecipePairConditional.step c)
  | .done r => .done r

def start (x y : Word) : Config := .forward (RecipePairConditional.start x y)

def result : Config → Option Bool
  | .done r => some r.equal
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

theorem widen {n m : ℕ} {a z : Config} (hn : n≤m) (h : Within n a z) : Within m a z := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk.trans hn,he⟩

theorem cond_lift (f : Cond → Config)
    (drive : ∀ c, (¬∃ r, c=.done r) → step (f c)=f (RecipePairConditional.step c))
    (n : ℕ) (q z : Cond) (h : RecipePairConditional.Within n q z) : Within n (f q) (f z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift f RecipePairConditional.run RecipePairConditional.step
    (fun c => ∃ r, c=.done r) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨r,rfl⟩;rfl) drive k q z he)

def price (w : ℕ) : ℕ := 42*w+22

theorem physical_equality {w x y : ℕ} (hx : x<2^w) (hy : y<2^w) :
    Within (price w) (start (bits w x) (bits w y))
      (.done ⟨bits w x,bits w y,bits w (conditional w x y).1.1,
        bits w (conditional w y x).1.1,(eqRun w x y).1⟩) := by
  let a := bits w x
  let b := bits w y
  let ab := conditional w x y
  let ba := conditional w y x
  let f : RecipePairConditional.Output := ⟨a,b,bits w ab.1.1,ab.1.2⟩
  let g : RecipePairConditional.Output := ⟨b,a,bits w ba.1.1,ba.1.2⟩
  have H0 := cond_lift .forward
    (by intro c h; cases c <;> first | rfl | exact False.elim (h ⟨_,rfl⟩))
    _ _ _ (RecipePairConditional.physical_conditional hx hy)
  have E0 : step (.forward (.done f))=
      .reverse f.difference f.ge (RecipePairConditional.start b a) := rfl
  have H1 := cond_lift (.reverse f.difference f.ge)
    (by intro c h; cases c <;> first | rfl | exact False.elim (h ⟨_,rfl⟩))
    _ _ _ (RecipePairConditional.physical_conditional hy hx)
  have E1 : step (.reverse f.difference f.ge (.done g))=
      .done ⟨a,b,f.difference,g.difference,(eqRun w x y).1⟩ := rfl
  exact widen (by unfold price RecipePairConditional.price;omega)
    (join (join (join H0 (one E0)) H1) (one E1))

theorem physical_eqRun {w x y : ℕ} (hx : x<2^w) (hy : y<2^w) :
    ∃ k≤price w, result (run k (start (bits w x) (bits w y)))=some (decide (x=y)) := by
  obtain ⟨k,hk,e⟩ := physical_equality hx hy
  exact ⟨k,hk,by rw [e,eqRun_spec hx hy];rfl⟩

end Patience.Orders.Query.RecipeTourEqualityMachine
