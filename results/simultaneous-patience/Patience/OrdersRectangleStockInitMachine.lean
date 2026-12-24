module
public import Patience.OrdersRectangleStockDepthMachine
public import Patience.OrdersRecipeStartStockMachine

/-! # Raw large rectangle through actual startStock initialization
Use exactly the real chosen depth, physically widened cap and
template produced by the prior raw controller. They move into the
existing initial stock, logarithm and dyadic power computation.
The result is ready for the source greedy layers, not an entry result. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleStockInitMachine

open Patience.Orders.Binary

abbrev Tape := List Unit
abbrev Word := List Bool
abbrev Raw := RectangleStockDepthMachine.Config
abbrev Init := RecipeStartStockMachine.Config

structure Parked where
  raw : RectangleStockDepthMachine.Parked
  selector : RecipeBinaryStockChooser.Parked
deriving DecidableEq, Repr

inductive Config
  | raw (c : Raw)
  | init (p : Parked) (c : Init)
deriving DecidableEq, Repr

abbrev Control := RectangleStockDepthMachine.Control ⊕ RecipeStartStockMachine.Control

def control : Config → Control
  | .raw c => .inl (RectangleStockDepthMachine.control c)
  | .init _ c => .inr (RecipeStartStockMachine.control c)

def step : Config → Config
  | .raw (.choose p (.choose f (.done n t r))) => .init ⟨p,f⟩ (RecipeStartStockMachine.start n t r)
  | .raw c => .raw (RectangleStockDepthMachine.step c)
  | .init p c => .init p (RecipeStartStockMachine.step c)

def start (exp : Tape) (w m n rank q i j : ℕ) : Config :=
  .raw (RectangleStockDepthMachine.start exp w m n rank q i j)

def result : Config → Option (Word × Word × Tape)
  | .init _ c => RecipeStartStockMachine.result c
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

theorem raw_lift (k : ℕ) (q z : Raw) (h : RectangleStockDepthMachine.run k q=z) :
    Within k (.raw q) (.raw z) := by
  let stop : Raw → Prop := fun c => ∃ p f n t r, c=.choose p (.choose f (.done n t r))
  refine lift Config.raw RectangleStockDepthMachine.run RectangleStockDepthMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨p,f,n,t,r,rfl⟩
    rfl
  · intro c hc
    cases c with
    | raw _ => rfl
    | choose p c =>
      cases c with
      | choose f c =>
        cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,_,rfl⟩)
      | _ => rfl

theorem init_run (p : Parked) (k : ℕ) (c : Init) :
    run k (.init p c)=.init p (RecipeStartStockMachine.run k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih _

def price (A w R : ℕ) :=
  let L := lastLevel A R+1
  let d := depth A R
  RectangleStockDepthMachine.price A w R+1+
    RecipeStartStockMachine.price (W L R) d (Nat.log 2 (R/stock d))

theorem physical_raw_init_frame {A w m n rank q i j : ℕ}
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    let R := Query.cap (min m n-rank+1)
    let W := W (lastLevel A R+1) R
    let d := depth A R
    let e := Nat.log 2 (R/stock d)
    ∃ k≤price A w R, ∃ p f,
      run k (start (List.replicate (A+1) ()) w m n rank q i j)=
        .init p (.power f (bits W 0) (.done (bits W 2) (bits W (2^e)))) ∧
      f.binaryCount=bits W e ∧ f.count=List.replicate e () ∧
      f.held.prior.prior.held=⟨List.replicate d (),List.replicate W false⟩ ∧
      f.held.prior.prior.cap=bits W R := by
  let R := Query.cap (min m n-rank+1)
  let L := lastLevel A R+1
  let W := Binary.W L R
  let d := depth A R
  let e := Nat.log 2 (R/stock d)
  let t := List.replicate W false
  let c := RectangleStockDepthMachine.start (List.replicate (A+1) ()) w m n rank q i j
  obtain ⟨k,hk,p,f,he⟩ := RectangleStockDepthMachine.physical_raw_depth_frame (A := A) (q := q) hm hn hk hi hj hL
  obtain ⟨i',hi',e'⟩ := raw_lift k c _ he
  have h0 : Within (RectangleStockDepthMachine.price A w R)
      (start (List.replicate (A+1) ()) w m n rank q i j)
        (.raw (.choose p (.choose f (.done (List.replicate d ()) t (bits W R))))) :=
    ⟨i',hi'.trans hk,e'⟩
  let p' : Parked := ⟨p,f⟩
  have e0 : step (.raw (.choose p (.choose f (.done (List.replicate d ()) t (bits W R)))))=
    .init p' (RecipeStartStockMachine.start (List.replicate d ()) t (bits W R)) := rfl
  have hR' : 1≤R := (le_cap_iff (r := 1) (by omega)).mpr (by omega)
  have hR : 0<R := hR'
  have hfit : stock d≤R := depth_fits hR A
  have hcap := capWidth L R
  have hw : 2<2^W := (by decide : 2<2^2).trans_le (Nat.pow_le_pow_right (by decide) (by unfold W Binary.W; omega))
  obtain ⟨k',hk',f',eq,hb,hu,ht,hr⟩ := RecipeStartStockMachine.physical_init_frame t
    (List.length_replicate ..) R d hw hcap (hfit.trans_lt hcap)
  obtain ⟨l,hl,eh⟩ := join h0 (one e0)
  exact ⟨l+k',Nat.add_le_add hl hk',p',f',by rw [run_add,eh,init_run,eq],hb,hu,ht,hr⟩

theorem physical_raw_init {A w m n rank q i j : ℕ}
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    let R := Query.cap (min m n-rank+1)
    let W := W (lastLevel A R+1) R
    let e := Nat.log 2 (R/stock (depth A R))
    ∃ k≤price A w R, result (run k (start (List.replicate (A+1) ()) w m n rank q i j))=
      some (bits W e,bits W (2^e),List.replicate e ()) := by
  obtain ⟨k,hk,p,f,he,hb,hu,_,_⟩ := physical_raw_init_frame (A := A) (q := q) hm hn hk hi hj hL
  exact ⟨k,hk,by rw [he]; simp only [result,RecipeStartStockMachine.result,hb,hu]⟩

end Patience.Orders.Query.RectangleStockInitMachine
