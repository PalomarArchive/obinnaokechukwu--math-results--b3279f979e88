module
public import Patience.OrdersRecipeStartStockQuotient
public import Patience.OrdersRecipeLevelSeeds

/-! # Exact actual startStock through its base-two logarithm
The real quotient enters the repeated division loop. Physically pop
one token from the quotient's widened width tape, generate the actual
zero seeds, and emit widened 2 from the real widened stock template.
No external zero-word, divisor, unary fuel or quotient is supplied. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeStartStockLog

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit
abbrev Quot := RecipeStartStockQuotient.Config

structure Prior where
  held : RecipeReserveMachine.Kept
  cap : Word
  remainder : Word
deriving DecidableEq, Repr

structure Past where
  prior : Prior
  stock : Word
deriving DecidableEq, Repr

inductive Config
  | quotient (c : Quot)
  | literal (f : Prior) (q : Word) (width : Tape) (c : SpanWordTransformMachine.Config)
  | zeros (f : Past) (q divisor : Word) (c : RecipeZeroSeedsMachine.Config)
  | log (f : Past) (spare : Word) (c : RecipeLogMachine.Config)
deriving DecidableEq, Repr

abbrev Control := RecipeStartStockQuotient.Control ⊕
  (SpanWordTransformMachine.Phase ⊕ (RecipeZeroSeedsMachine.Phase ⊕ RecipeLogMachine.Control))

def control : Config → Control
  | .quotient c => .inl (RecipeStartStockQuotient.control c)
  | .literal _ _ _ c => .inr (.inl c.pc)
  | .zeros _ _ _ c => .inr (.inr (.inl c.pc))
  | .log _ _ c => .inr (.inr (.inr (RecipeLogMachine.control c)))

def step : Config → Config
  | .quotient (.done p x a q r (()::width)) =>
      .literal ⟨p,x,r⟩ q width (SpanWordTransformMachine.start (.literal 2) a)
  | .quotient c => .quotient (RecipeStartStockQuotient.step c)
  | .literal f q width ⟨.done,a,[],[],d⟩ =>
      .zeros ⟨f,a⟩ q d (RecipeZeroSeedsMachine.start width)
  | .literal f q width c => .literal f q width (SpanWordTransformMachine.step c)
  | .zeros f q d ⟨.done,[],width,z0,z1,z2⟩ => .log f z2 (.ready ⟨width,d,z0,z1⟩ q)
  | .zeros f q d c => .zeros f q d (RecipeZeroSeedsMachine.step c)
  | .log f z c => .log f z (RecipeLogMachine.step c)

def start (n : Tape) (t x : Word) : Config := .quotient (RecipeStartStockQuotient.start n t x)

def result : Config → Option Word
  | .log _ _ (.done f _) => some f.count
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

theorem quotient_lift (k : ℕ) (q z : Quot) (h : RecipeStartStockQuotient.Within k q z) :
    Within k (.quotient q) (.quotient z) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift Config.quotient RecipeStartStockQuotient.run RecipeStartStockQuotient.step
    (fun c => ∃ p x a q r w, c=.done p x a q r (()::w)) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨p,x,a,q,r,w,rfl⟩; rfl)
    (by
      intro c hc
      cases c with
      | done p x a q r w => cases w <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,_,_,rfl⟩)
      | _ => rfl) i q z he
  exact ⟨l,hl.trans hi,eq⟩

theorem literal_lift (f : Prior) (q : Word) (w : Tape) (k : ℕ) (a z : SpanWordTransformMachine.Config)
    (h : SpanWordTransformMachine.run k a=z) : Within k (.literal f q w a) (.literal f q w z) := by
  let stop : SpanWordTransformMachine.Config → Prop := fun c => ∃ t a, c=⟨.done,t,[],[],a⟩
  refine lift (.literal f q w) SpanWordTransformMachine.run SpanWordTransformMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k a z h
  · rintro c ⟨t,a,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,t,tmp,rev,a⟩
    cases pc <;> try rfl
    cases tmp <;> cases rev <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem zeros_lift (f : Past) (q d : Word) (k : ℕ) (a z : RecipeZeroSeedsMachine.Config)
    (h : RecipeZeroSeedsMachine.run k a=z) : Within k (.zeros f q d a) (.zeros f q d z) := by
  let stop : RecipeZeroSeedsMachine.Config → Prop := fun c => ∃ w a b d, c=⟨.done,[],w,a,b,d⟩
  refine lift (.zeros f q d) RecipeZeroSeedsMachine.run RecipeZeroSeedsMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k a z h
  · rintro c ⟨w,a,b,d,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,r,w,a,b,d⟩
    cases pc <;> try rfl
    cases r <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,rfl⟩)

theorem log_run (f : Past) (z : Word) (k : ℕ) (c : RecipeLogMachine.Config) :
    run k (.log f z c)=.log f z (RecipeLogMachine.run k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih _

def price (w n : ℕ) := RecipeStartStockQuotient.price w n+
  w*RecipeLogMachine.localPrice w+12*w+15

theorem physical_log {w : ℕ} (t : Word) (ht : t.length=w) (R n : ℕ)
    (h2 : 2<2^w) (hx : R<2^w) (hs : stock n<2^w) :
    ∃ f rem, Within (price w n) (start (List.replicate n ()) t (bits w R))
      (.log ⟨⟨⟨List.replicate n (),t⟩,bits w R,bits (w+1) (R%stock n)⟩,
         bits (w+1) (stock n)⟩ (bits w 0)
         (.done (RecipeLogMachine.frame w 2 (Nat.log 2 (R/stock n)) f) rem)) := by
  let x := bits w R
  let a := bits (w+1) (stock n)
  let q := bits w (R/stock n)
  let r := bits (w+1) (R%stock n)
  let j := List.replicate n ()
  let p : RecipeReserveMachine.Kept := ⟨j,t⟩
  let u := List.replicate w ()
  let f : Prior := ⟨p,x,r⟩
  let g : Past := ⟨f,a⟩
  let z := bits w 0
  let d := bits (w+1) 2
  have h0 := quotient_lift _ _ _ (RecipeStartStockQuotient.physical_quotient t ht R n hx hs)
  have e0 : step (.quotient (.done p x a q r (()::u)))=
    .literal f q u (SpanWordTransformMachine.start (.literal 2) a) := rfl
  have h1a := SpanWordTransformMachine.literal_input 2 a
  simp only [a,bits_length] at h1a
  have h1 := literal_lift f q u _ _ _ h1a
  have e1 : step (.literal f q u ⟨.done,a,[],[],d⟩)=.zeros g q d (RecipeZeroSeedsMachine.start u) := rfl
  have hZ := RecipeZeroSeedsMachine.input w
  rw [←DivisionMachine.bits_zero] at hZ
  have h2' := zeros_lift g q d _ _ _ hZ
  have e2 : step (.zeros g q d ⟨.done,[],u,z,z,z⟩)=
    .log g z (.ready (RecipeLogMachine.frame w 2 0 u) q) := rfl
  have hw : 0<w := by
    by_contra hh
    have he : w=0 := by omega
    simp [he] at h2
  have hq := (Nat.div_le_self R (stock n)).trans_lt hx
  have hlog := (logRun_spec w 2 w (R/stock n) hw (by decide) h2 (le_refl _) hq).1
  obtain ⟨f',rem,k,hk,he⟩ := RecipeLogMachine.physical_logRun hw (by decide) h2 (le_refl _) hq
  rw [hlog] at he
  have h3 : Within (w*RecipeLogMachine.localPrice w+1) (.log g z (.ready (RecipeLogMachine.frame w 2 0 u) q))
      (.log g z (.done (RecipeLogMachine.frame w 2 (Nat.log 2 (R/stock n)) f') rem)) :=
    ⟨k,hk,by rw [log_run,he]⟩
  have H := join (join (join (join (join (join h0 (one e0)) h1) (one e1)) h2') (one e2)) h3
  refine ⟨f',rem,?_⟩
  have hp : RecipeStartStockQuotient.price w n+1+(7*(w+1)+3)+1+(5*w+1)+1+
      (w*RecipeLogMachine.localPrice w+1)=price w n := by unfold price; omega
  simpa only [hp,start,SpanWordTransformMachine.price,f,g,z,a,p,j,x,r] using H

end Patience.Orders.Query.RecipeStartStockLog
