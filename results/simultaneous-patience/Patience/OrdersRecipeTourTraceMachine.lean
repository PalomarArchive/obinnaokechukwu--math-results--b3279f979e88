module
public import Patience.OrdersRecipeTourMainReadMachine

/-! # Actual rawTraceRun from two encoded action labels
One row record and zero, one, or two main records occupy fixed physical banks.
The signature is a mathematical view of those banks, not a free list append in
the machine. The row/group words are copied only when a second query needs
them, with the actual preserving binary-word transfer. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourTraceMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Action := RecipeLabelMachine.Encoded
abbrev F := RecipeTourFirstReadMachine.Config
abbrev M := RecipeTourMainReadMachine.Config
abbrev W := SpanWordTransformMachine.Config
abbrev Read := RecipeTourFirstReadMachine.Read

inductive Tail
  | repeatFirst
  | main (row group : Word)
deriving DecidableEq, Repr

inductive Config
  | route (r : Word) (x y : Action)
  | empty (r : Word) (x y : Action)
  | single (r : Word) (y : Action) (f : F)
  | copyU (r : Word) (t : Tail) (g : Word) (c : W)
  | copyG (r : Word) (t : Tail) (u u' : Word) (c : W)
  | paired (r : Word) (t : Tail) (u g : Word) (f : F)
  | repeated (r : Word) (row main : F)
  | full (row : F) (main : M)
deriving DecidableEq, Repr

def actionTag : Action → Fin 6
  | .outside => 0 | .left => 1 | .grid .. => 2
  | .pin _ => 3 | .pad _ => 4 | .right => 5

def tailTag : Tail → Bool
  | .repeatFirst => false
  | .main .. => true

abbrev Control := ((Bool × Fin 6 × Fin 6) ⊕ ((Fin 3 × Bool × RecipeTourFirstReadMachine.Control) ⊕
  ((Bool × Bool × SpanWordTransformMachine.Phase) ⊕ RecipeTourMainReadMachine.Control)))

def control : Config → Control
  | .route _ x y => .inl (false,actionTag x,actionTag y)
  | .empty _ x y => .inl (true,actionTag x,actionTag y)
  | .single _ _ c => .inr (.inl (0,false,RecipeTourFirstReadMachine.control c))
  | .paired _ t _ _ c => .inr (.inl (1,tailTag t,RecipeTourFirstReadMachine.control c))
  | .repeated _ _ c => .inr (.inl (2,false,RecipeTourFirstReadMachine.control c))
  | .copyU _ t _ c => .inr (.inr (.inl (false,tailTag t,c.pc)))
  | .copyG _ t _ _ c => .inr (.inr (.inl (true,tailTag t,c.pc)))
  | .full _ c => .inr (.inr (.inr (RecipeTourMainReadMachine.control c)))

def firstDone (f : F) : Bool :=
  match f with
  | .column _ _ (.keep _) | .column _ _ (.done ..) => true
  | _ => false

def copy (w : Word) : W := SpanWordTransformMachine.start (.mask true) w

def routeGrid (r u g : Word) (y : Action) : Config :=
  match y with
  | .grid v h => .copyU r (.main v h) g (copy u)
  | .right => .copyU r .repeatFirst g (copy u)
  | y => .single r y (RecipeTourFirstReadMachine.start u g)

def step : Config → Config
  | .route r (.grid u g) y => routeGrid r u g y
  | .route r x y => .empty r x y
  | .single r y f => .single r y (RecipeTourFirstReadMachine.step f)
  | .copyU r t g ⟨.done,u,[],[],x⟩ => .copyG r t u x (copy g)
  | .copyU r t g c => .copyU r t g (SpanWordTransformMachine.step c)
  | .copyG r t u x ⟨.done,g,[],[],y⟩ => .paired r t u g (RecipeTourFirstReadMachine.start x y)
  | .copyG r t u x c => .copyG r t u x (SpanWordTransformMachine.step c)
  | .paired r t u g f =>
    if firstDone f then
      match t with
      | .repeatFirst => .repeated r f (RecipeTourFirstReadMachine.start u g)
      | .main v h => .full f (RecipeTourMainReadMachine.start r u g v h)
    else .paired r t u g (RecipeTourFirstReadMachine.step f)
  | .repeated r f m => .repeated r f (RecipeTourFirstReadMachine.step m)
  | .full f m => .full f (RecipeTourMainReadMachine.step m)
  | q => q

def start (r : Word) (x y : Action) : Config := .route r x y

def result : Config → Option (List Read)
  | .empty .. => some []
  | .single _ _ f => (RecipeTourFirstReadMachine.result f).map (fun x => [x])
  | .repeated _ f g => do
    let a ← RecipeTourFirstReadMachine.result f
    let b ← RecipeTourFirstReadMachine.result g
    pure [a,b]
  | .full f r => do
    let a ← RecipeTourFirstReadMachine.result f
    let b ← RecipeTourMainReadMachine.result r
    pure (a::b)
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

theorem copy_lift (f : W → Config)
    (drive : ∀ c, (¬∃ t a, c=⟨.done,t,[],[],a⟩) → step (f c)=f (SpanWordTransformMachine.step c))
    {n : ℕ} {x z : W} (h : SpanWordTransformMachine.run n x=z) : Within n (f x) (f z) :=
  lift f SpanWordTransformMachine.run SpanWordTransformMachine.step
    (fun c => ∃ t a, c=⟨.done,t,[],[],a⟩) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨t,a,rfl⟩;rfl) drive n x z h

theorem firstDone_stable (f : F) (h : firstDone f=true) : RecipeTourFirstReadMachine.step f=f := by
  cases f <;> simp [firstDone] at h
  rename_i u a c
  cases c <;> simp at h
  all_goals rfl

theorem firstDone_result (f : F) (a : Read) (h : RecipeTourFirstReadMachine.result f=some a) :
    firstDone f=true := by
  cases f <;> simp [RecipeTourFirstReadMachine.result] at h
  rename_i u x c
  cases c <;> simp [RecipeTourColumnMachine.result] at h
  all_goals rfl

theorem first_lift (f : F → Config) (stop : F → Prop)
    (stable : ∀ c, stop c → RecipeTourFirstReadMachine.step c=c)
    (drive : ∀ c, ¬stop c → step (f c)=f (RecipeTourFirstReadMachine.step c))
    {n : ℕ} {x z : F} (h : RecipeTourFirstReadMachine.Within n x z) : Within n (f x) (f z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift f RecipeTourFirstReadMachine.run RecipeTourFirstReadMachine.step stop
    (fun _ => rfl) (fun _ _ => rfl) stable drive k x z he)

theorem main_lift (f : F) {n : ℕ} {x z : M} (h : RecipeTourMainReadMachine.Within n x z) :
    Within n (.full f x) (.full f z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.full f) RecipeTourMainReadMachine.run RecipeTourMainReadMachine.step
    (fun _ => False) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ h => h.elim) (fun _ _ => rfl) k x z he)

theorem first_record {w u g : ℕ} (hg : g<2^w) (hw : 3<2^w) :
    ∃ z, RecipeTourFirstReadMachine.Within (RecipeTourFirstReadMachine.price w)
      (RecipeTourFirstReadMachine.start (bits w u) (bits w g)) z ∧
      RecipeTourFirstReadMachine.result z=some (RecipeTourFirstReadMachine.encode w
        (u,(columnRun w g (firstRun w g).1).1)) := by
  obtain ⟨z,hz,e⟩ := RecipeTourFirstReadMachine.physical_firstRead (u:=u) hg hw
  exact ⟨z,hz,by
    unfold firstReadRun at e
    cases h : RecipeTourFirstReadMachine.result z <;> simp_all⟩

def pairSetupPrice (w : ℕ) : ℕ :=
  2*SpanWordTransformMachine.price w+2+RecipeTourFirstReadMachine.price w

theorem physical_pairSetup (r : Word) (t : Tail) {w u g : ℕ} (hg : g<2^w) (hw : 3<2^w) :
    ∃ f, Within (pairSetupPrice w) (.copyU r t (bits w g) (copy (bits w u)))
      (.paired r t (bits w u) (bits w g) f) ∧
      RecipeTourFirstReadMachine.result f=some (RecipeTourFirstReadMachine.encode w
        (u,(columnRun w g (firstRun w g).1).1)) := by
  let us := bits w u
  let gs := bits w g
  have cu := SpanWordTransformMachine.mask_input true us
  have cg := SpanWordTransformMachine.mask_input true gs
  simp only [us,gs,bits_length,ite_true] at cu cg
  have H0 := copy_lift (.copyU r t gs) (by
    intro c hc; rcases c with ⟨p,a,b,o,z⟩; cases p <;> try rfl
    cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) cu
  have H1 := copy_lift (.copyG r t us us) (by
    intro c hc; rcases c with ⟨p,a,b,o,z⟩; cases p <;> try rfl
    cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) cg
  have E0 : step (.copyU r t gs ⟨.done,us,[],[],us⟩)=.copyG r t us us (copy gs) := rfl
  have E1 : step (.copyG r t us us ⟨.done,gs,[],[],gs⟩)=.paired r t us gs
    (RecipeTourFirstReadMachine.start us gs) := rfl
  obtain ⟨f,hf,ef⟩ := first_record (u:=u) hg hw
  have H2 := first_lift (.paired r t us gs) (fun q => firstDone q=true) firstDone_stable
    (by intro q h; simp [step,h]) hf
  exact ⟨f,widen (by unfold pairSetupPrice;omega) (join (join (join (join H0 (one E0)) H1) (one E1)) H2),ef⟩

def price (w : ℕ) : ℕ := 426*w+238

def fits (r : ℕ) : RawAction → Prop
  | .grid _ g => g<r
  | _ => True

def source (w r : ℕ) (x y : RawAction) : List Read :=
  (rawTraceRun w r x y).1.map (RecipeTourFirstReadMachine.encode w)

theorem physical_nonGrid {w r : ℕ} (x y : RawAction) (h : ∀ u g, x ≠ .grid u g) :
    ∃ z, Within (price w) (start (bits w r) (RecipeLabelMachine.encode w x) (RecipeLabelMachine.encode w y)) z ∧
      result z=some (source w r x y) := by
  cases x
  case grid u g => exact False.elim (h u g rfl)
  all_goals
    exact ⟨_,widen (by unfold price;omega) (one rfl), by cases y <;> rfl⟩

def singleTail : RawAction → Prop
  | .grid .. | .right => False
  | _ => True

theorem physical_single {w r u g : ℕ} (y : RawAction) (hy : singleTail y) (hg : g<2^w) (hw : 3<2^w) :
    ∃ z, Within (price w)
      (start (bits w r) (RecipeLabelMachine.encode w (.grid u g)) (RecipeLabelMachine.encode w y)) z ∧
      result z=some (source w r (.grid u g) y) := by
  obtain ⟨f,hf,ef⟩ := first_record (u:=u) hg hw
  let rs := bits w r
  let us := bits w u
  let gs := bits w g
  let ys := RecipeLabelMachine.encode w y
  have E : step (start rs (.grid us gs) ys)=.single rs ys (RecipeTourFirstReadMachine.start us gs) := by
    cases y <;> first | rfl | exact False.elim hy
  have H := first_lift (.single rs ys) (fun _ => False) (fun _ e => e.elim) (fun _ _ => rfl) hf
  refine ⟨_,widen (by unfold price RecipeTourFirstReadMachine.price;omega) (join (one E) H),?_⟩
  cases y <;> first | exact False.elim hy | simp [result,ef,source,rawTraceRun,firstReadRun]

theorem physical_repeat {w r u g : ℕ} (hg : g<2^w) (hw : 3<2^w) :
    ∃ z, Within (price w)
      (start (bits w r) (RecipeLabelMachine.encode w (.grid u g)) (RecipeLabelMachine.encode w .right)) z ∧
      result z=some (source w r (.grid u g) .right) := by
  let rs := bits w r
  let us := bits w u
  let gs := bits w g
  have E0 : step (start rs (.grid us gs) .right)=.copyU rs .repeatFirst gs (copy us) := rfl
  obtain ⟨f,hf,ef⟩ := physical_pairSetup rs .repeatFirst (u:=u) hg hw
  have E1 : step (.paired rs .repeatFirst us gs f)=.repeated rs f (RecipeTourFirstReadMachine.start us gs) := by
    simp [step,firstDone_result f _ ef]
  obtain ⟨m,hm,em⟩ := first_record (u:=u) hg hw
  have H := first_lift (.repeated rs f) (fun _ => False) (fun _ e => e.elim) (fun _ _ => rfl) hm
  refine ⟨_,widen (by unfold price pairSetupPrice SpanWordTransformMachine.price RecipeTourFirstReadMachine.price;omega)
    (join (join (join (one E0) hf) (one E1)) H),?_⟩
  simp [result,ef,em,source,rawTraceRun,firstReadRun]

theorem physical_full {w r u g v h : ℕ} (hr : r<2^w) (hg : g<r) (hh : h<r) (hw : 3<2^w) :
    ∃ z, Within (price w) (start (bits w r) (RecipeLabelMachine.encode w (.grid u g))
      (RecipeLabelMachine.encode w (.grid v h))) z ∧ result z=some (source w r (.grid u g) (.grid v h)) := by
  let rs := bits w r
  let us := bits w u
  let gs := bits w g
  let vs := bits w v
  let hs := bits w h
  let t : Tail := .main vs hs
  have E0 : step (start rs (.grid us gs) (.grid vs hs))=.copyU rs t gs (copy us) := rfl
  obtain ⟨f,hf,ef⟩ := physical_pairSetup rs t (u:=u) (hg.trans hr) hw
  have E1 : step (.paired rs t us gs f)=.full f (RecipeTourMainReadMachine.start rs us gs vs hs) := by
    simp [step,firstDone_result f _ ef,t]
  obtain ⟨m,hm,em⟩ := RecipeTourMainReadMachine.physical_mainRead (u:=u) (v:=v) hr hg hh
  have H := main_lift f hm
  refine ⟨_,widen (by unfold price pairSetupPrice SpanWordTransformMachine.price RecipeTourFirstReadMachine.price
                        RecipeTourMainReadMachine.price;omega) (join (join (join (one E0) hf) (one E1)) H),?_⟩
  simp [result,ef,em,source,rawTraceRun,firstReadRun]

theorem physical_rawTrace {w r : ℕ} {x y : RawAction} (hr : r<2^w) (hx : fits r x) (hy : fits r y)
    (hw : 3<2^w) :
    ∃ z, Within (price w) (start (bits w r) (RecipeLabelMachine.encode w x) (RecipeLabelMachine.encode w y)) z ∧
      result z=some (source w r x y) := by
  cases x
  case grid u g =>
    change g<r at hx
    cases y
    case grid v h => exact physical_full hr hx hy hw
    case right => exact physical_repeat (hx.trans hr) hw
    all_goals exact physical_single _ trivial (hx.trans hr) hw
  all_goals exact physical_nonGrid _ _ (by intro u g h; cases h)

end Patience.Orders.Query.RecipeTourTraceMachine
