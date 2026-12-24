module
public import Patience.OrdersRecipeTestStockMachine

/-! # Exact short-circuit physical stock-depth selection
The current candidate is a real unary tape. A test returns that same
number of tokens (reconstructed from the actual traversal), the
restored cap and the live width template. On failure pop one candidate
token; on success stop immediately, without a further reserve query.
Zero is returned without testing, just as in chooseDigit. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeStockChooserMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit

inductive Config
  | ready (n : Tape) (t cap : Word)
  | trial (c : RecipeTestStockMachine.Config)
  | done (n : Tape) (t cap : Word)
deriving DecidableEq, Repr

abbrev Control := Bool ⊕ RecipeTestStockMachine.Control

def control : Config → Control
  | .ready _ _ _ => .inl false
  | .trial c => .inr (RecipeTestStockMachine.control c)
  | .done _ _ _ => .inl true

def step : Config → Config
  | .ready [] t r => .done [] t r
  | .ready (()::n) t r => .trial (RecipeTestStockMachine.start (()::n) t r)
  | .trial (.done p r true) => .done p.level p.template r
  | .trial (.done ⟨()::n,t⟩ r false) => .ready n t r
  | .trial (.done ⟨[],t⟩ r false) => .ready [] t r
  | .trial c => .trial (RecipeTestStockMachine.step c)
  | .done n t r => .done n t r

def result : Config → Option Tape
  | .done n _ _ => some n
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

theorem trial_lift (k : ℕ) (q z : RecipeTestStockMachine.Config)
    (h : RecipeTestStockMachine.Within k q z) : Within k (.trial q) (.trial z) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift Config.trial RecipeTestStockMachine.run RecipeTestStockMachine.step
    (fun c => ∃ p r b, c=.done p r b) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨p,r,b,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)) i q z he
  exact ⟨l,hl.trans hi,eq⟩

def trialMajorant (w L : ℕ) := 7*w+5+L*RecipeReserveMachine.levelMajorant w L+23*w+13

def price (w L n : ℕ) := n*(trialMajorant w L+2)+1

theorem trial_price_le (w L n : ℕ) (h : n≤L) :
    RecipeTestStockMachine.price w n≤trialMajorant w L := by
  have hp := RecipeReserveMachine.price_majorant w 0 n L (by omega)
  have hn := Nat.mul_le_mul_right (RecipeReserveMachine.levelMajorant w L) h
  unfold trialMajorant RecipeTestStockMachine.price
  omega

set_option maxRecDepth 2048 in
theorem physical_choose (L R n : ℕ) (hn : n≤L) (t : Word) (ht : t.length=W L R) :
    Within (price (W L R) L n) (.ready (List.replicate n ()) t (bits (W L R) R))
      (.done (List.replicate (chooseDigit (testStock L R) n).1 ()) t (bits (W L R) R)) := by
  let w := W L R
  let cap := bits w R
  induction n with
  | zero =>
    refine ⟨1,by simp only [price,Nat.zero_mul,Nat.zero_add,Nat.le_refl],?_⟩
    rfl
  | succ n ih =>
    let u := List.replicate n ()
    let b := (testStock L R (n+1)).1
    obtain ⟨i,hi,he⟩ := RecipeTestStockMachine.physical_testStock L R (n+1) hn t ht
    have h0 : RecipeTestStockMachine.Within (trialMajorant w L)
        (RecipeTestStockMachine.start (()::u) t cap) (.done ⟨()::u,t⟩ cap b) :=
      ⟨i,hi.trans (trial_price_le w L (n+1) hn),he⟩
    have h1 := trial_lift _ _ _ h0
    have e0 : step (.ready (()::u) t cap)=.trial (RecipeTestStockMachine.start (()::u) t cap) := rfl
    have h2 := join (one e0) h1
    cases hb : b
    · have e1 : step (.trial (.done ⟨()::u,t⟩ cap b))=.ready u t cap := by rw [hb]; rfl
      have hh := join (join h2 (one e1)) (ih (by omega))
      have hc : 1+trialMajorant w L+1+price w L n=price w L (n+1) := by
        unfold price
        rw [Nat.succ_mul n (trialMajorant w L+2)]
        omega
      rw [hc] at hh
      have hchoose : (chooseDigit (testStock L R) (n+1)).1=(chooseDigit (testStock L R) n).1 := by
        change b=false at hb
        simp only [chooseDigit,show (testStock L R (n+1)).1=false from hb,Bool.false_eq_true,ite_false]
      simpa only [hchoose,List.replicate_succ,u,cap,w] using hh
    · have e1 : step (.trial (.done ⟨()::u,t⟩ cap b))=.done (()::u) t cap := by rw [hb]; rfl
      obtain ⟨k,hk,ek⟩ := join h2 (one e1)
      have hz : k≤price w L (n+1) := by
        unfold price
        rw [Nat.succ_mul n (trialMajorant w L+2)]
        omega
      have hchoose : (chooseDigit (testStock L R) (n+1)).1=n+1 := by
        simp only [chooseDigit,show (testStock L R (n+1)).1=true from hb,ite_true]
      refine ⟨k,hz,?_⟩
      simpa only [hchoose,List.replicate_succ,u,cap,w] using ek

theorem physical_plannedDepth (A R : ℕ) (t : Word) (ht : t.length=W (lastLevel A R+1) R) :
    let L := lastLevel A R+1
    let w := W L R
    ∃ k≤price w L L,
      result (run k (.ready (List.replicate L ()) t (bits w R)))=
        some (List.replicate (depth A R) ()) := by
  let L := lastLevel A R+1
  obtain ⟨k,hk,he⟩ := physical_choose L R L (le_refl _) t ht
  refine ⟨k,hk,?_⟩
  rw [he]
  exact congrArg (fun n => some (List.replicate n ())) (plannedDepth_spec A R).1

end Patience.Orders.Query.RecipeStockChooserMachine
