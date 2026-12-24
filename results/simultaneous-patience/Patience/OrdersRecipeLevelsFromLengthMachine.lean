module
public import Patience.OrdersRecipeWorkspaceTapeMachine
public import Patience.OrdersRecipeLevelSeeds

/-! # Actual source buildLevels directly from physical unary input length
A fixed-parameter unary exponent and the cap length tape are the only
input data. The actual work width, binary length, widened divisor and
zero banks are generated physically and transferred to the checked
power/logarithm/increment controller. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeLevelsFromLengthMachine

open Patience.Orders.Binary

abbrev Tape := List Unit
abbrev Word := List Bool

structure Held where
  exponent : Tape
  width : Tape
  zeroTest : Word
  zeroAcc : Word
deriving DecidableEq, Repr

inductive Config
  | width (c : RecipeWorkspaceTapeMachine.Config)
  | zeros (ell exponent : Tape) (c : RecipeZeroSeedsMachine.Config)
  | encode (f : Held) (c : RecipeUnaryValueMachine.Config)
  | literal (f : Held) (base : Word) (c : SpanWordTransformMachine.Config)
  | widen (f : Held) (base : Word) (c : CapWidthMachine.Config)
  | levels (oldDivisorWidth : Tape) (c : RecipeLevelsMachine.Config)
deriving DecidableEq, Repr

abbrev Control := RecipeWorkspaceTapeMachine.Phase ⊕
  (RecipeZeroSeedsMachine.Phase ⊕ (RecipeUnaryValueMachine.Control ⊕
  (SpanWordTransformMachine.Phase ⊕ ((CapWidthMachine.Phase × Fin 4) ⊕ RecipeLevelsMachine.Control))))

def control : Config → Control
  | .width c => .inl c.pc
  | .zeros _ _ c => .inr (.inl c.pc)
  | .encode _ c => .inr (.inr (.inl (RecipeUnaryValueMachine.control c)))
  | .literal _ _ c => .inr (.inr (.inr (.inl c.pc)))
  | .widen _ _ c => .inr (.inr (.inr (.inr (.inl (c.pc,c.bump)))))
  | .levels _ c => .inr (.inr (.inr (.inr (.inr (RecipeLevelsMachine.control c)))))

/-- The zero test word moves into the literal child, then its restored source returns to the parked frame. No duplicate zero-test bank is kept during the scan. -/
def step : Config → Config
  | .width c =>
    match c with
    | ⟨.done,ell,exp,[],[],w⟩ => .zeros ell exp (RecipeZeroSeedsMachine.start w)
    | _ => .width (RecipeWorkspaceTapeMachine.step c)
  | .zeros ell exp c =>
    match c with
    | ⟨.done,[],w,z0,z1,z2⟩ => .encode ⟨exp,w,z1,z2⟩ (.ready ell z0)
    | _ => .zeros ell exp (RecipeZeroSeedsMachine.step c)
  | .encode f c =>
    match c with
    | .done b => .literal {f with zeroTest := []} b (SpanWordTransformMachine.start (.literal 9) f.zeroTest)
    | _ => .encode f (RecipeUnaryValueMachine.step c)
  | .literal f b c =>
    match c with
    | ⟨.done,z,[],[],d⟩ => .widen {f with zeroTest := z} b (CapWidthMachine.start 1 d)
    | _ => .literal f b (SpanWordTransformMachine.step c)
  | .widen f b c =>
    match c with
    | ⟨.done,_,[],[],d,w⟩ =>
      .levels w (.power ⟨f.width,d,f.zeroTest,f.zeroAcc⟩ (RecipePowerMachine.start f.exponent b))
    | _ => .widen f b (CapWidthMachine.step c)
  | .levels old c => .levels old (RecipeLevelsMachine.step c)

def result : Config → Option Word
  | .levels _ c => RecipeLevelsMachine.result c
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

theorem width_lift (n : ℕ) (q z : RecipeWorkspaceTapeMachine.Config)
    (h : RecipeWorkspaceTapeMachine.run n q=z) : Within n (.width q) (.width z) := by
  refine lift (.width) RecipeWorkspaceTapeMachine.run RecipeWorkspaceTapeMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [RecipeWorkspaceTapeMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,ell,rounds,sl,sr,width⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem zeros_lift (ell exp : Tape) (n : ℕ) (q z : RecipeZeroSeedsMachine.Config)
    (h : RecipeZeroSeedsMachine.run n q=z) : Within n (.zeros ell exp q) (.zeros ell exp z) := by
  refine lift (.zeros ell exp) RecipeZeroSeedsMachine.run RecipeZeroSeedsMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [RecipeZeroSeedsMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,r,w,z0,z1,z2⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem encode_lift (f : Held) (n : ℕ) (q z : RecipeUnaryValueMachine.Config)
    (h : RecipeUnaryValueMachine.run n q=z) : Within n (.encode f q) (.encode f z) := by
  refine lift (.encode f) RecipeUnaryValueMachine.run RecipeUnaryValueMachine.step (fun c => ∃ x, c=.done x)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    obtain ⟨v,e⟩ := h
    subst c
    rfl
  · intro c hc
    cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)

theorem literal_lift (f : Held) (x : Word) (n : ℕ) (q z : SpanWordTransformMachine.Config)
    (h : SpanWordTransformMachine.run n q=z) : Within n (.literal f x q) (.literal f x z) := by
  refine lift (.literal f x) SpanWordTransformMachine.run SpanWordTransformMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [SpanWordTransformMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,src,save,rev,out⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem widen_lift (f : Held) (x : Word) (n : ℕ) (q z : CapWidthMachine.Config)
    (h : CapWidthMachine.run n q=z) : Within n (.widen f x q) (.widen f x z) := by
  refine lift (.widen f x) CapWidthMachine.run CapWidthMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [CapWidthMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,b,src,sav,out,n⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

theorem levels_run (n : ℕ) (old : Tape) (c : RecipeLevelsMachine.Config) :
    run n (.levels old c)=.levels old (RecipeLevelsMachine.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

private theorem bits_zero (w : ℕ) : bits w 0=List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [bits,List.replicate_succ] using congrArg (false::·) ih

def start (length exponent : Tape) : Config :=
  .width (RecipeWorkspaceTapeMachine.start length exponent)

def setupPrice (A ell : ℕ) :=
  let w := initWidth A ell
  RecipeWorkspaceTapeMachine.price ell (A+1)+ell*(28*w+17)+17*w+15

set_option maxHeartbeats 800000 in
theorem physical_frame (A ell : ℕ) :
    let w := initWidth A ell
    Within (setupPrice A ell) (start (List.replicate ell ()) (List.replicate (A+1) ()))
      (.levels (List.replicate (w+1) ()) (RecipeLevelsMachine.start A ell)) := by
  let w := initWidth A ell
  let wt := List.replicate w ()
  let t := List.replicate ell ()
  let exp := List.replicate (A+1) ()
  let z := bits w 0
  let f : Held := ⟨exp,wt,z,z⟩
  obtain ⟨_,hell,_,h9,_⟩ := RecipeLevelsMachine.work_width_fits A ell
  have h0 := width_lift _ _ _ (RecipeWorkspaceTapeMachine.literal_source_width A ell)
  have e0 : step (.width ⟨.done,t,exp,[],[],wt⟩)=
      .zeros t exp (RecipeZeroSeedsMachine.start wt) := rfl
  have hz := RecipeZeroSeedsMachine.input w
  rw [←bits_zero] at hz
  have h1 := zeros_lift t exp _ _ _ hz
  have e1 : step (.zeros t exp ⟨.done,[],wt,z,z,z⟩)=.encode f (.ready t z) := rfl
  have hu := RecipeUnaryValueMachine.input (a := 0) (n := ell) (by simpa only [Nat.zero_add] using hell)
  obtain ⟨k,hk,hu⟩ := hu
  simp only [Nat.zero_add] at hu
  obtain ⟨j,hj,he⟩ := encode_lift f k _ _ hu
  have h2 : Within (ell*(28*w+17)+1) (.encode f (.ready t z)) (.encode f (.done (bits w ell))) :=
    ⟨j,hj.trans hk,he⟩
  have e2 : step (.encode f (.done (bits w ell)))=
    .literal {f with zeroTest := []} (bits w ell) (SpanWordTransformMachine.start (.literal 9) z) := rfl
  have hlit := SpanWordTransformMachine.literal_input 9 z
  simp only [z,bits_length] at hlit
  have h3 := literal_lift {f with zeroTest := []} (bits w ell) _ _ _ hlit
  have e3 : step (.literal {f with zeroTest := []} (bits w ell) ⟨.done,z,[],[],bits w 9⟩)=
    .widen f (bits w ell) (CapWidthMachine.start 1 (bits w 9)) := rfl
  have h4 := widen_lift f (bits w ell) _ _ _ (CapWidthMachine.widens 1 h9)
  have e4 : step (.widen f (bits w ell) ⟨.done,1,[],[],bits (w+1) 9,List.replicate (w+1) ()⟩)=
    .levels (List.replicate (w+1) ()) (RecipeLevelsMachine.start A ell) := rfl
  have h := join (join (join (join (join (join (join (join (join h0 (one e0)) h1) (one e1))
    h2) (one e2)) h3) (one e3)) h4) (one e4)
  obtain ⟨i,hi,he'⟩ := h
  refine ⟨i,?_,he'⟩
  simp only [SpanWordTransformMachine.price,CapWidthMachine.price,show (1 : Fin 4).val=1 from rfl] at hi
  change i≤RecipeWorkspaceTapeMachine.price ell (A+1)+ell*(28*w+17)+17*w+15
  change i≤RecipeWorkspaceTapeMachine.price ell (A+1)+1+(5*w+1)+1+
    (ell*(28*w+17)+1)+1+(7*w+3)+1+(5*w+2*1+3)+1 at hi
  omega

def price (A ell : ℕ) := setupPrice A ell+RecipeLevelsMachine.price A ell

theorem physical_raw_buildLevels (A ell : ℕ) (he : 0<ell) :
    ∃ k≤price A ell,
      result (run k (start (List.replicate ell ()) (List.replicate (A+1) ())))=
        some (bits (initWidth A ell) (buildLevels A ell).1) := by
  obtain ⟨k,hk,h⟩ := physical_frame A ell
  obtain ⟨l,hl,f,r,e,hr⟩ := RecipeLevelsMachine.physical_buildLevels A ell he
  exact ⟨k+l,Nat.add_le_add hk hl,by rw [run_add,h,levels_run,e]; exact congrArg some hr⟩

end Patience.Orders.Query.RecipeLevelsFromLengthMachine
