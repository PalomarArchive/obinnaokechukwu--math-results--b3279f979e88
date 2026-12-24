module
public import Patience.OrdersRectangleStockInitMachine
public import Patience.OrdersRecipeGreedyTraceMachine

/-! # Actual raw rectangle through the greedy numeric recipe
Transfer genuine dyadic initial product, cap, depth and width
template to all original getFactors layers. The real unary initial
two-prefix and finite reverse selected-digit stream together encode
the exact returned logical recipe; no prepared record list external. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleGreedyTraceMachine

open Patience.Orders.Binary

abbrev Tape := List Unit
abbrev Word := List Bool
abbrev Digits := RecipeGreedyTraceMachine.Digits
abbrev Raw := RectangleStockInitMachine.Config

structure Parked where
  raw : RectangleStockInitMachine.Parked
  init : RecipeStartStockMachine.AfterCopy
  zero : Word
  two : Word

def moved (f : RecipeStartStockMachine.AfterCopy) : RecipeStartStockMachine.AfterCopy :=
  let h := f.held
  let p := h.prior
  let a := p.prior
  {f with held := {h with prior := {p with prior := {a with held := ⟨[],[]⟩,cap := []}}}}

inductive Config
  | raw (c : Raw)
  | trace (p : Parked) (c : RecipeGreedyTraceMachine.Config)

abbrev Control := RectangleStockInitMachine.Control ⊕ RecipeGreedyTraceMachine.Control

def control : Config → Control
  | .raw c => .inl (RectangleStockInitMachine.control c)
  | .trace _ c => .inr (RecipeGreedyTraceMachine.control c)

def step : Config → Config
  | .raw (.init p (.power f zero (.done two c))) =>
    let h := f.held.prior.prior
    .trace ⟨p,moved f,zero,two⟩
      (RecipeGreedyTraceMachine.start [] h.held.level h.held.template h.cap c)
  | .raw c => .raw (RectangleStockInitMachine.step c)
  | .trace p c => .trace p (RecipeGreedyTraceMachine.step c)

def start (exp : Tape) (w m n rank q i j : ℕ) : Config :=
  .raw (RectangleStockInitMachine.start exp w m n rank q i j)

def result : Config → Option (Tape × Digits × Word)
  | .trace p (.done f d) => some (p.init.count,d,f.product)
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

theorem raw_lift (k : ℕ) (q z : Raw) (h : RectangleStockInitMachine.run k q=z) :
    Within k (.raw q) (.raw z) := by
  let stop : Raw → Prop := fun c => ∃ p f z a b, c=.init p (.power f z (.done a b))
  refine lift Config.raw RectangleStockInitMachine.run RectangleStockInitMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨p,f,z,a,b,rfl⟩
    rfl
  · intro c hc
    cases c with
    | raw _ => rfl
    | init p c =>
      cases c with
      | power f z c =>
        cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,_,rfl⟩)
      | _ => rfl

theorem trace_run (p : Parked) (k : ℕ) (c : RecipeGreedyTraceMachine.Config) :
    run k (.trace p c)=.trace p (RecipeGreedyTraceMachine.run k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih _

def price (A w R : ℕ) :=
  let L := lastLevel A R+1
  RectangleStockInitMachine.price A w R+1+RecipeGreedyTraceMachine.price (W L R) L 0 (depth A R)

theorem width_trace_recipe (A R : ℕ) :
    let n := depth A R
    let e := Nat.log 2 (R/stock n)
    let d := RecipeGreedyTraceMachine.trace R n 0 (2^e)
    List.replicate e Factor.two++RecipeGreedyTraceMachine.expand 0 d=recipe A R := by
  simp only [RecipeGreedyTraceMachine.expand_trace,recipe,recipeAt]

theorem order_trace_recipe (A R : ℕ) :
    let n := depth A R
    let c := 2^(Nat.log 2 (R/stock n))
    pass R n 0 c=width (recipe A R) := by
  simp only [recipe,recipeAt,width_append,width_twos,record_eq]

set_option maxRecDepth 2048 in
theorem physical_raw_trace {A w m n rank q i j : ℕ}
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    let R := Query.cap (min m n-rank+1)
    let W := W (lastLevel A R+1) R
    let d := depth A R
    let e := Nat.log 2 (R/stock d)
    ∃ k≤price A w R, ∃ p f,
      run k (start (List.replicate (A+1) ()) w m n rank q i j)=
        .trace p (.done f (RecipeGreedyTraceMachine.trace R d 0 (2^e)).reverse) ∧
      p.init.count=List.replicate e () ∧ f.level=List.replicate d () ∧
      f.template=List.replicate W false ∧ f.cap=bits W R ∧ f.product=bits W (width (recipe A R)) := by
  let R := Query.cap (min m n-rank+1)
  let L := lastLevel A R+1
  let W := Binary.W L R
  let d := depth A R
  let e := Nat.log 2 (R/stock d)
  let c := 2^e
  let x := bits W c
  let t := List.replicate W false
  let r := bits W R
  let dv := List.replicate d ()
  let fEnd : RecipeGreedyTraceMachine.Kept := ⟨dv,t,r,bits W (pass R d 0 c)⟩
  let raw := RectangleStockInitMachine.start (List.replicate (A+1) ()) w m n rank q i j
  obtain ⟨k,hk,p,f,he,_,hu,ht,hr⟩ := RectangleStockInitMachine.physical_raw_init_frame (A := A) (q := q) hm hn hk hi hj hL
  obtain ⟨i',hi',e'⟩ := raw_lift k raw _ he
  let p' : Parked := ⟨p,moved f,bits W 0,bits W 2⟩
  have h0 : Within (RectangleStockInitMachine.price A w R)
      (start (List.replicate (A+1) ()) w m n rank q i j)
      (.raw (.init p (.power f (bits W 0) (.done (bits W 2) x)))) :=
    ⟨i',hi'.trans hk,e'⟩
  have e0 : step (.raw (.init p (.power f (bits W 0) (.done (bits W 2) x))))=
    .trace p' (RecipeGreedyTraceMachine.start [] dv t r x) := by
    change Config.trace p' (RecipeGreedyTraceMachine.start [] f.held.prior.prior.held.level
      f.held.prior.prior.held.template f.held.prior.prior.cap x)=_
    rw [ht,hr]
  have hR : 0<R := (le_cap_iff (r := 1) (by omega)).mpr (by omega)
  have hstock := depth_fits hR A
  have hstock0 := stock_pos d
  have hq : R/stock d≠0 := ne_of_gt ((Nat.le_div_iff_mul_le hstock0).2 (by simpa only [Nat.one_mul] using hstock))
  have hfit : c*reserve 0 d≤R := by
    rw [reserve_zero]
    exact (Nat.le_div_iff_mul_le hstock0).mp (Nat.pow_log_le_self 2 hq)
  have hL' : 0+d≤L := by
    rw [Nat.zero_add]
    exact Nat.findGreatest_le (P := fun n => stock n≤R) L
  have hc : 0<c := by unfold c; positivity
  obtain ⟨k',hk',eq⟩ := RecipeGreedyTraceMachine.physical_trace L R t (List.length_replicate ..) 0 d c [] hc hL' hfit
  simp only [List.replicate_zero,Nat.zero_add,List.append_nil] at eq
  obtain ⟨l,hl,eh⟩ := join h0 (one e0)
  refine ⟨l+k',Nat.add_le_add hl hk',p',fEnd,?_,hu,rfl,rfl,rfl,?_⟩
  · rw [run_add,eh,trace_run]
    exact congrArg (Config.trace p') eq
  · exact congrArg (bits W) (order_trace_recipe A R)

theorem physical_raw_recipe_code {A w m n rank q i j : ℕ}
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    let R := Query.cap (min m n-rank+1)
    let W := W (lastLevel A R+1) R
    ∃ k≤price A w R, ∃ e d,
      result (run k (start (List.replicate (A+1) ()) w m n rank q i j))=
        some (e,d,bits W (width (recipe A R))) ∧
      List.replicate e.length Factor.two++RecipeGreedyTraceMachine.expand 0 d.reverse=recipe A R := by
  obtain ⟨k,hk,p,f,he,hu,_,_,_,hx⟩ := physical_raw_trace (A := A) (q := q) hm hn hk hi hj hL
  let R := Query.cap (min m n-rank+1)
  let d := (RecipeGreedyTraceMachine.trace R (depth A R) 0 (2^(Nat.log 2 (R/stock (depth A R))))).reverse
  refine ⟨k,hk,p.init.count,d,⟨?_,?_⟩⟩
  · rw [he]; simp only [result,hx,d,R]
  · simp only [d,hu,List.length_replicate,List.reverse_reverse]
    exact width_trace_recipe A _

end Patience.Orders.Query.RectangleGreedyTraceMachine
