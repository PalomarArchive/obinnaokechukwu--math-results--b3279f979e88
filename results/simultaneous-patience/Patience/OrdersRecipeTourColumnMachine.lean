module
public import Patience.OrdersRecipeNumberedAction

/-! # Physical source columnRun
Compare the candidate column to the removed group and increment only when the
original conditional says the candidate lies below it. All preserved input
and trial banks remain distinct. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourColumnMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Add := CapArithmeticMachine.Config
abbrev Cond := RecipePairConditional.Config

inductive Config
  | compare (c : Cond)
  | increment (f : RecipePairConditional.Output) (c : Add)
  | keep (f : RecipePairConditional.Output)
  | done (f : RecipePairConditional.Output) (d : CapArithmeticMachine.Result)
deriving DecidableEq, Repr

abbrev Control := RecipePairConditional.Control ⊕ (CapArithmeticMachine.Control ⊕ Bool)

def control : Config → Control
  | .compare c => .inl (RecipePairConditional.control c)
  | .increment _ c => .inr (.inl (CapArithmeticMachine.control c))
  | .keep _ => .inr (.inr false)
  | .done .. => .inr (.inr true)

def step : Config → Config
  | .compare (.done f) =>
    if f.ge then .keep f
    else .increment {f with left := []} (CapArithmeticMachine.start .add1 f.left)
  | .compare c => .compare (RecipePairConditional.step c)
  | .increment f (.done d) => .done f d
  | .increment f c => .increment f (CapArithmeticMachine.step c)
  | c => c

def start (g j : Word) : Config := .compare (RecipePairConditional.start j g)

def result : Config → Option Word
  | .keep f => some f.left
  | .done _ d => some d.out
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

theorem add_lift (f : RecipePairConditional.Output) {n : ℕ} {x z : Add}
    (h : CapArithmeticMachine.Within n x z) : Within n (.increment f x) (.increment f z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.increment f) CapArithmeticMachine.run CapArithmeticMachine.step
    (fun c => ∃ z, c=.done z) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨z,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) k x z he)

def price (w : ℕ) : ℕ := 47*w+25

theorem physical_column {w g j : ℕ} (hg : g<2^w) (hj : j+1<2^w) :
    ∃ z, Within (price w) (start (bits w g) (bits w j)) z ∧
      result z=some (bits w (columnRun w g j).1) := by
  let gs := bits w g
  let js := bits w j
  let c := conditional w j g
  let f : RecipePairConditional.Output := ⟨js,gs,bits w c.1.1,c.1.2⟩
  have hj' : j<2^w := by omega
  have H := cond_lift .compare
    (by intro q h; cases q <;> first | rfl | exact False.elim (h ⟨_,rfl⟩))
    _ _ _ (RecipePairConditional.physical_conditional hj' hg)
  by_cases hc : c.1.2
  · have E : step (.compare (.done f))=.keep f := by simp [step,f,hc]
    refine ⟨_,widen (by unfold price RecipePairConditional.price;omega) (join H (one E)),?_⟩
    change some js=some (bits w (if c.1.2 then (j,c.2) else
      ((plus w j 1).1,c.2+(plus w j 1).2)).1)
    rw [ite_eq_left hc]
  · let f' : RecipePairConditional.Output := {f with left := []}
    let d : CapArithmeticMachine.Result := ⟨js,bits w 1,[],[],bits w (j+1)⟩
    have E0 : step (.compare (.done f))=.increment f' (CapArithmeticMachine.start .add1 js) := by
      simp [step,f,f',hc]
    have E1 : step (.increment f' (.done d))=.done f' d := rfl
    have H' := join (join (join H (one E0)) (add_lift f' (CapArithmeticMachine.physical_add1 hj))) (one E1)
    refine ⟨_,widen (by unfold price RecipePairConditional.price;omega) H',?_⟩
    change some (bits w (j+1))=some (bits w (if c.1.2 then (j,c.2) else
      ((plus w j 1).1,c.2+(plus w j 1).2)).1)
    rw [ite_eq_right hc,plus_spec hj]

end Patience.Orders.Query.RecipeTourColumnMachine
