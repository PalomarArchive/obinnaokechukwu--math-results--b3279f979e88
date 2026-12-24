module
public import Patience.OrdersRecipeTourSuccessorMachine

/-! # Physical firstReadRun as a one-record tape
Make one paid canonical copy of the group retained for the column conversion,
compute the actual first target, then move the resulting word into the actual
column machine. The row word already forms the record's first field. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourFirstReadMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev First := RecipeTourFirstMachine.Config
abbrev Column := RecipeTourColumnMachine.Config
abbrev Lit := SpanWordTransformMachine.Config

structure Read where
  row : Word
  column : Word
deriving DecidableEq, Repr

inductive Config
  | copy (u : Word) (c : Lit)
  | first (u g : Word) (c : First)
  | column (u : Word) (f : RecipeTourEqualityMachine.Output) (c : Column)
deriving DecidableEq, Repr

abbrev Control := SpanWordTransformMachine.Phase ⊕
  (RecipeTourFirstMachine.Control ⊕ RecipeTourColumnMachine.Control)

def control : Config → Control
  | .copy _ c => .inl c.pc
  | .first _ _ c => .inr (.inl (RecipeTourFirstMachine.control c))
  | .column _ _ c => .inr (.inr (RecipeTourColumnMachine.control c))

def step : Config → Config
  | .copy u ⟨.done,g,[],[],x⟩ => .first u g (RecipeTourFirstMachine.start x)
  | .copy u c => .copy u (SpanWordTransformMachine.step c)
  | .first u g (.done f a) => .column u f (RecipeTourColumnMachine.start g a)
  | .first u g c => .first u g (RecipeTourFirstMachine.step c)
  | .column u f c => .column u f (RecipeTourColumnMachine.step c)

def start (u g : Word) : Config := .copy u (SpanWordTransformMachine.start (.mask true) g)

def result : Config → Option Read
  | .column u _ c => (RecipeTourColumnMachine.result c).map (Read.mk u)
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

theorem copy_lift (u : Word) {n : ℕ} {x z : Lit} (h : SpanWordTransformMachine.run n x=z) :
    Within n (.copy u x) (.copy u z) :=
  lift (.copy u) SpanWordTransformMachine.run SpanWordTransformMachine.step
    (fun c => ∃ t a, c=⟨.done,t,[],[],a⟩) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨t,a,rfl⟩;rfl)
    (by intro c hc; rcases c with ⟨p,a,b,o,z⟩
        cases p <;> try rfl
        cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) n x z h

theorem first_lift (u g : Word) {n : ℕ} {x z : First}
    (h : RecipeTourFirstMachine.Within n x z) : Within n (.first u g x) (.first u g z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.first u g) RecipeTourFirstMachine.run RecipeTourFirstMachine.step
    (fun c => ∃ f a, c=.done f a) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨f,a,rfl⟩;rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) k x z he)

theorem column_lift (u : Word) (f : RecipeTourEqualityMachine.Output) {n : ℕ} {x z : Column}
    (h : RecipeTourColumnMachine.Within n x z) : Within n (.column u f x) (.column u f z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.column u f) RecipeTourColumnMachine.run RecipeTourColumnMachine.step
    (fun _ => False) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ h => h.elim) (fun _ _ => rfl) k x z he)

theorem first_handoff (u g a : Word) (x : First) (h : RecipeTourFirstMachine.result x=some a) :
    ∃ f, step (.first u g x)=.column u f (RecipeTourColumnMachine.start g a) := by
  cases x <;> simp [RecipeTourFirstMachine.result] at h
  subst a
  exact ⟨_,rfl⟩

def price (w : ℕ) : ℕ := 110*w+61

def encode (w : ℕ) (a : Patience.TourOracle.Address) : Read := ⟨bits w a.1,bits w a.2⟩

theorem physical_firstRead {w u g : ℕ} (hg : g<2^w) (hw : 3<2^w) :
    ∃ z, Within (price w) (start (bits w u) (bits w g)) z ∧
      (result z).toList=(firstReadRun w u g).1.map (encode w) := by
  let us := bits w u
  let gs := bits w g
  let a := (firstRun w g).1
  have h1 : 1<2^w := by omega
  have ha : a+1<2^w := by
    unfold a
    rw [firstRun_spec hg h1]
    unfold Patience.Tour.firstTarget
    change (if g=1 then 2 else 1)+1<2^w
    split <;> omega
  have l := SpanWordTransformMachine.mask_input true gs
  simp only [gs,bits_length,ite_true] at l
  have H0 := copy_lift us l
  have E0 : step (.copy us ⟨.done,gs,[],[],gs⟩)=.first us gs (RecipeTourFirstMachine.start gs) := rfl
  obtain ⟨x,hx,ex⟩ := RecipeTourFirstMachine.physical_first hg h1
  obtain ⟨f,E1⟩ := first_handoff us gs (bits w a) x ex
  obtain ⟨y,hy,ey⟩ := RecipeTourColumnMachine.physical_column hg ha
  have H := join (join (join (join H0 (one E0)) (first_lift us gs hx)) (one E1)) (column_lift us f hy)
  refine ⟨_,widen
    (by unfold price SpanWordTransformMachine.price RecipeTourFirstMachine.price RecipeTourColumnMachine.price;omega) H,?_⟩
  simp [result,ey,firstReadRun,encode,us,a]

end Patience.Orders.Query.RecipeTourFirstReadMachine
