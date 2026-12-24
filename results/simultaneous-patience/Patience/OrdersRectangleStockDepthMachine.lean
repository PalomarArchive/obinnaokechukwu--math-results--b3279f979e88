module
public import Patience.OrdersRecipeBinaryStockChooser
public import Patience.OrdersRectangleLevelMachine

/-! # Raw large rectangle through exact physical stock-depth choice
The real padded-span cap and binary level already computed from the
raw dimensions feed the binary stock chooser. Its two input banks
move out of the preceding owner records. No prepared trial width or
candidate tuple is externally supplied. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleStockDepthMachine

open Patience.Orders.Binary

abbrev Tape := List Unit
abbrev Raw := RectangleLevelMachine.Config
abbrev Choose := RecipeBinaryStockChooser.Config

structure Parked where
  raw : RectangleLevelMachine.Held
  width : Tape
  log : RecipeLevelsMachine.LogFrame
  arithmetic : RecipeBaseFactorMachine.Kept
deriving DecidableEq, Repr

inductive Config
  | raw (c : Raw)
  | choose (p : Parked) (c : Choose)
deriving DecidableEq, Repr

abbrev Control := RectangleLevelMachine.Control ⊕ RecipeBinaryStockChooser.Control

def control : Config → Control
  | .raw c => .inl (RectangleLevelMachine.control c)
  | .choose _ c => .inr (RecipeBinaryStockChooser.control c)

def step : Config → Config
  | .raw (.levels p (.levels width (.done log r))) =>
    .choose ⟨{p with cap := []},width,log,RecipeBaseFactorMachine.keep r⟩
      (RecipeBinaryStockChooser.start r.out p.cap)
  | .raw c => .raw (RectangleLevelMachine.step c)
  | .choose p c => .choose p (RecipeBinaryStockChooser.step c)

def start (exp : Tape) (w m n rank q i j : ℕ) : Config :=
  .raw (RectangleLevelMachine.start exp w m n rank q i j)

def result : Config → Option Tape
  | .choose _ c => RecipeBinaryStockChooser.result c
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

theorem raw_lift (k : ℕ) (q z : Raw) (h : RectangleLevelMachine.run k q=z) :
    Within k (.raw q) (.raw z) := by
  let stop : Raw → Prop := fun c => ∃ p w f r, c=.levels p (.levels w (.done f r))
  refine lift Config.raw RectangleLevelMachine.run RectangleLevelMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨p,w,f,r,rfl⟩
    rfl
  · intro c hc
    cases c with
    | raw c => rfl
    | levels p c =>
      cases c with
      | levels w c =>
        cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,rfl⟩)
      | _ => rfl

theorem choose_run (p : Parked) (k : ℕ) (c : Choose) :
    run k (.choose p c)=.choose p (RecipeBinaryStockChooser.run k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih _

private theorem raw_output (c : Raw) (x y : List Bool) (h : RectangleLevelMachine.result c=some (x,y)) :
    ∃ p w f r, c=.levels p (.levels w (.done f r)) ∧ p.cap=x ∧ r.out=y := by
  cases c with
  | raw _ => cases h
  | levels p c =>
    cases c with
    | levels w c =>
      cases c with
      | done f r =>
        have e : (p.cap,r.out)=(x,y) := Option.some.inj h
        exact ⟨p,w,f,r,rfl,(Prod.mk.inj e).1,(Prod.mk.inj e).2⟩
      | _ => cases h
    | _ => cases h

theorem level_fits (A R : ℕ) : lastLevel A R+1<2^(initWidth A (inputLength R)) := by
  let ell := inputLength R
  let w := initWidth A ell
  obtain ⟨hw,_,hp,h9,hm⟩ := RecipeLevelsMachine.work_width_fits A ell
  have hg := (logRun_spec w 9 w (ell^(A+1)) (by omega) (by decide)
    h9 (le_refl _) hp).2.2
  change Nat.log 9 (ell^(A+1))+1<2^w
  exact (Nat.succ_le_succ hg).trans_lt hm

def price (A w R : ℕ) :=
  RectangleLevelMachine.price A w (inputLength R)+1+
  RecipeBinaryStockChooser.price (initWidth A (inputLength R)) (lastLevel A R+1) R

theorem physical_raw_depth_frame {A w m n rank q i j : ℕ}
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    let R := Query.cap (min m n-rank+1)
    let W := W (lastLevel A R+1) R
    ∃ k≤price A w R, ∃ p f,
      run k (start (List.replicate (A+1) ()) w m n rank q i j)=
        .choose p (.choose f (.done (List.replicate (depth A R) ())
          (List.replicate W false) (bits W R))) := by
  let R := Query.cap (min m n-rank+1)
  let ell := inputLength R
  let s := initWidth A ell
  let L := lastLevel A R+1
  let W := W L R
  let e := List.replicate (A+1) ()
  let c := RectangleLevelMachine.start e w m n rank q i j
  have h0 := RectangleLevelMachine.physical_raw_level (A := A) (q := q) hm hn hk hi hj hL
  have h1 : (buildLevels A ell).1=L := (buildLevels_spec A ell (Nat.succ_pos _)).1
  change ∃ k≤RectangleLevelMachine.price A w ell, RectangleLevelMachine.result (RectangleLevelMachine.run k c)=
    some (bits ell R,bits s (buildLevels A ell).1) at h0
  rw [h1] at h0
  obtain ⟨k,hk,he⟩ := h0
  obtain ⟨p,width,f,r,eq,hcap,hl⟩ := raw_output (RectangleLevelMachine.run k c) (bits ell R) (bits s L) he
  obtain ⟨i',hi',ea⟩ := raw_lift k c _ eq
  let p' : Parked := ⟨{p with cap := []},width,f,RecipeBaseFactorMachine.keep r⟩
  have h2 : Within (RectangleLevelMachine.price A w ell) (start e w m n rank q i j)
      (.raw (.levels p (.levels width (.done f r)))) := ⟨i',hi'.trans hk,ea⟩
  have h3 : step (.raw (.levels p (.levels width (.done f r))))=
      .choose p' (RecipeBinaryStockChooser.start (bits s L) (bits ell R)) := by
    rw [←hcap,←hl]; rfl
  obtain ⟨k',hk',f',hp⟩ := RecipeBinaryStockChooser.physical_binary_chooser_frame (R := R) (level_fits A R)
  have hd : (chooseDigit (testStock L R) L).1=depth A R := (plannedDepth_spec A R).1
  rw [hd] at hp
  obtain ⟨l,hl,eh⟩ := join h2 (one h3)
  exact ⟨l+k',Nat.add_le_add hl hk',p',f',by rw [run_add,eh,choose_run,hp]⟩

theorem physical_raw_depth {A w m n rank q i j : ℕ}
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    let R := Query.cap (min m n-rank+1)
    ∃ k≤price A w R, result (run k (start (List.replicate (A+1) ()) w m n rank q i j))=
      some (List.replicate (depth A R) ()) := by
  obtain ⟨k,hk,p,f,he⟩ := physical_raw_depth_frame (A := A) (q := q) hm hn hk hi hj hL
  exact ⟨k,hk,by rw [he]; rfl⟩

end Patience.Orders.Query.RectangleStockDepthMachine
