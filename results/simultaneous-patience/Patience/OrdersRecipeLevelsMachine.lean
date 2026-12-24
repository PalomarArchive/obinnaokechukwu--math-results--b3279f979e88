module
public import Patience.OrdersRecipePowerMachine
public import Patience.OrdersRecipeLogMachine

/-! # Exact buildLevels arithmetic from its prepared physical input words
Retain width and fixed literal banks during the actual powW pass,
then use the genuine repeated source logarithm before executing the
source increment. The cap word need not already be available here
except for its numeric normalized length encoded in the frame.
This stage does not materialize a recipe or prepare its own frame.
-/
@[expose] public section
namespace Patience.Orders.Query.RecipeLevelsMachine

open Patience.Orders.Binary

abbrev Word := List Bool

structure ReadyFrame where
  count : List Unit
  divisor : Word
  zero : Word
  acc : Word
deriving DecidableEq, Repr

structure LogFrame where
  base : Word
  dividend : Word
  logFrame : RecipeLogMachine.Frame
deriving DecidableEq, Repr

inductive Config
  | power (f : ReadyFrame) (c : RecipePowerMachine.Config)
  | log (base : Word) (c : RecipeLogMachine.Config)
  | incr (f : LogFrame) (c : CapArithmeticMachine.Config)
  | done (f : LogFrame) (r : CapArithmeticMachine.Result)
deriving DecidableEq, Repr

abbrev Control := RecipePowerMachine.Control ⊕
  (RecipeLogMachine.Control ⊕ (CapArithmeticMachine.Control ⊕ Unit))

def control : Config → Control
  | .power _ c => .inl (RecipePowerMachine.control c)
  | .log _ c => .inr (.inl (RecipeLogMachine.control c))
  | .incr _ c => .inr (.inr (.inl (CapArithmeticMachine.control c)))
  | .done _ _ => .inr (.inr (.inr ()))

/-- The logarithm count moves into the increment child; only a blank count slot remains in the parked frame. Its original bits remain solely in the increment result source bank. -/
def step : Config → Config
  | .power f c =>
    match c with
    | .done b x => .log b (.ready ⟨f.count,f.divisor,f.zero,f.acc⟩ x)
    | _ => .power f (RecipePowerMachine.step c)
  | .log b c =>
    match c with
    | .done f x => .incr ⟨b,x,{f with count := []}⟩ (CapArithmeticMachine.start .add1 f.count)
    | _ => .log b (RecipeLogMachine.step c)
  | .incr f c =>
    match c with
    | .done r => .done f r
    | _ => .incr f (CapArithmeticMachine.step c)
  | .done f r => .done f r

def result : Config → Option Word
  | .done _ r => some r.out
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

theorem power_lift (f : ReadyFrame) (n : ℕ) (a z : RecipePowerMachine.Config)
    (h : RecipePowerMachine.Within n a z) : Within n (.power f a) (.power f z) := by
  obtain ⟨k,hk,hr⟩ := h
  have he := lift (.power f) RecipePowerMachine.run RecipePowerMachine.step
    (fun c => ∃ b x, c=.done b x) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨b,x,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) k a z hr
  obtain ⟨j,hj,e⟩ := he
  exact ⟨j,hj.trans hk,e⟩

theorem log_lift (b : Word) (n : ℕ) (a z : RecipeLogMachine.Config)
    (h : RecipeLogMachine.Within n a z) : Within n (.log b a) (.log b z) := by
  obtain ⟨k,hk,hr⟩ := h
  have he := lift (.log b) RecipeLogMachine.run RecipeLogMachine.step
    (fun c => ∃ f q, c=.done f q) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨f,q,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) k a z hr
  obtain ⟨j,hj,e⟩ := he
  exact ⟨j,hj.trans hk,e⟩

theorem incr_lift (f : LogFrame) (n : ℕ) (a z : CapArithmeticMachine.Config)
    (h : CapArithmeticMachine.Within n a z) : Within n (.incr f a) (.incr f z) := by
  obtain ⟨k,hk,hr⟩ := h
  have he := lift (.incr f) CapArithmeticMachine.run CapArithmeticMachine.step
    (fun c => ∃ r, c=.done r) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨r,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) k a z hr
  obtain ⟨j,hj,e⟩ := he
  exact ⟨j,hj.trans hk,e⟩

def inputFrame (w : ℕ) : ReadyFrame :=
  ⟨List.replicate w (),bits (w+1) 9,bits w 0,bits w 0⟩

def start (A ell : ℕ) : Config :=
  let w := initWidth A ell
  .power (inputFrame w) (RecipePowerMachine.start (List.replicate (A+1) ()) (bits w ell))

def price (A ell : ℕ) : ℕ :=
  let w := initWidth A ell
  RecipePowerMachine.price w (A+1)+w*RecipeLogMachine.localPrice w+26*w+17

theorem work_width_fits (A ell : ℕ) :
    let w := initWidth A ell
    5≤w ∧ ell<2^w ∧ ell^(A+1)<2^w ∧ 9<2^w ∧ w+1<2^w := by
  let w := initWidth A ell
  have hw : 5≤w := by unfold w initWidth; omega
  have hw' : ell*(A+1)<w := by unfold w initWidth; omega
  have hlen : ell≤ell*(A+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h0 : ell<2^ell := Nat.lt_pow_self (by decide : 1<2)
  have h1 := Nat.pow_le_pow_left h0.le (A+1)
  rw [←pow_mul] at h1
  have h2 : 9<2^5 := by decide
  have hh : 2^(w-1)*2=2^w := by rw [←pow_succ,show w-1+1=w by omega]
  have hlt : w-1<2^(w-1) := Nat.lt_pow_self (by decide : 1<2)
  have hlast : w+1<2^w := by rw [←hh]; omega
  exact ⟨hw,h0.trans_le (Nat.pow_le_pow_right (by decide) (hlen.trans hw'.le)),
    h1.trans_lt (Nat.pow_lt_pow_right (by decide) hw'),
    h2.trans_le (Nat.pow_le_pow_right (by decide) hw),hlast⟩

set_option maxHeartbeats 650000 in
theorem physical_buildLevels (A ell : ℕ) (he : 0<ell) :
    let w := initWidth A ell
    ∃ k≤price A ell, ∃ f r,
      run k (start A ell)=.done f r ∧ r.out=bits w (buildLevels A ell).1 := by
  let w := initWidth A ell
  let b := ell^(A+1)
  let z := (logRun w 9 w b).1
  let f := inputFrame w
  obtain ⟨hw,hell,hb,h9,hInc⟩ := work_width_fits A ell
  change 5≤w at hw
  change ell<2^w at hell
  change b<2^w at hb
  change 9<2^w at h9
  change w+1<2^w at hInc
  have hwp : 0<w := by omega
  have p0 := RecipePowerMachine.physical_powW (n := A+1) hell he hb
  rw [powW_spec w ell (A+1) he hell hb] at p0
  have h0 := power_lift f _ _ _ p0
  have e0 : step (.power f (.done (bits w ell) (bits w b)))=
      .log (bits w ell) (.ready (RecipeLogMachine.frame w 9 0 (List.replicate w ())) (bits w b)) := rfl
  obtain ⟨ts,q,p1⟩ := RecipeLogMachine.physical_logRun hwp (by decide : 2≤9) h9 (le_refl _) hb
  have h1 := log_lift (bits w ell) _ _ _ p1
  let g : LogFrame := ⟨bits w ell,q,{RecipeLogMachine.frame w 9 z ts with count := []}⟩
  have e1 : step (.log (bits w ell) (.done (RecipeLogMachine.frame w 9 z ts) q))=
     .incr g (CapArithmeticMachine.start .add1 (bits w z)) := rfl
  have hlog := logRun_spec w 9 w b hwp (by decide) h9 (le_refl _) hb
  have hal : z≤w := by
    change (logRun w 9 w b).1≤w
    rw [hlog.1]
    exact hlog.2.2
  have hz : z+1<2^w := (Nat.succ_le_succ hal).trans_lt hInc
  have h2 := incr_lift g _ _ _ (CapArithmeticMachine.physical_add1 hz)
  let r : CapArithmeticMachine.Result := ⟨bits w z,bits w 1,[],[],bits w (z+1)⟩
  have e2 : step (.incr g (.done r))=.done g r := rfl
  obtain ⟨k,hk,e⟩ := join (join (join (join (join h0 (one e0)) h1) (one e1)) h2) (one e2)
  refine ⟨k,?_,g,r,e,?_⟩
  · change k≤RecipePowerMachine.price w (A+1)+w*RecipeLogMachine.localPrice w+26*w+17
    omega
  · change bits w (z+1)=_
    change bits w (z+1)=bits w (plus w (logRun w 9 w (powW w ell (A+1)).1).1 1).1
    rw [powW_spec w ell (A+1) he hell hb]
    change bits w (z+1)=bits w (plus w z 1).1
    rw [plus_spec hz]

theorem physical_lastLevel (A ell : ℕ) (he : 0<ell) :
    ∃ k≤price A ell, result (run k (start A ell))=
      some (bits (initWidth A ell) (Nat.log 9 (ell^(A+1))+1)) := by
  obtain ⟨k,hk,f,r,h,out⟩ := physical_buildLevels A ell he
  refine ⟨k,hk,?_⟩
  rw [h]
  exact congrArg some (out.trans (congrArg (bits (initWidth A ell)) (buildLevels_spec A ell he).1))

end Patience.Orders.Query.RecipeLevelsMachine
