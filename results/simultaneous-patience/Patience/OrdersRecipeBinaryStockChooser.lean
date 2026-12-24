module
public import Patience.OrdersRecipeStockWidthFrameMachine
public import Patience.OrdersRecipeUnaryDecodeMachine
public import Patience.OrdersRecipeStockChooserMachine

/-! # Actual physical depth search directly from binary L and cap
Supply only the two existing binary words: decode the level, generate
stock padding from it, physically form the widened cap and a genuinely
distinct template, and run the source short-circuit chooser.
All earlier phase residuals have distinct ownership and remain parked. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeBinaryStockChooser

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit
abbrev Decode := RecipeBinaryToUnaryMachine.Config
abbrev Padding := RecipeStockWidthPaddingMachine.Config
abbrev Frame := RecipeStockWidthFrameMachine.Config
abbrev Choice := RecipeStockChooserMachine.Config

structure Parked where
  binaryLevel : Word
  unit : Tape
  duplicate : Tape
  square : Tape
  rounds : Tape
deriving DecidableEq, Repr

inductive Config
  | decode (cap : Word) (c : Decode)
  | padding (level cap : Word) (c : Padding)
  | frame (p : Parked) (level : Tape) (c : Frame)
  | choose (p : Parked) (c : Choice)
deriving DecidableEq, Repr

abbrev Control := RecipeBinaryToUnaryMachine.Control ⊕
  (RecipeStockWidthPaddingMachine.Control ⊕ (RecipeStockWidthFrameMachine.Phase ⊕ RecipeStockChooserMachine.Control))

def control : Config → Control
  | .decode _ c => .inl (RecipeBinaryToUnaryMachine.control c)
  | .padding _ _ c => .inr (.inl (RecipeStockWidthPaddingMachine.control c))
  | .frame _ _ c => .inr (.inr (.inl c.pc))
  | .choose _ c => .inr (.inr (.inr (RecipeStockChooserMachine.control c)))

def step : Config → Config
  | .decode x (.decode b ⟨.done,[],n,[]⟩) => .padding b x (.seed n)
  | .decode x c => .decode x (RecipeBinaryToUnaryMachine.step c)
  | .padding b x (.done ⟨u,l,d⟩ sq r w) =>
      .frame ⟨b,u,d,sq,r⟩ l (RecipeStockWidthFrameMachine.start x w)
  | .padding b x c => .padding b x (RecipeStockWidthPaddingMachine.step c)
  | .frame f l ⟨.done,[],[],[],t,x⟩ => .choose f (.ready l t x)
  | .frame f l c => .frame f l (RecipeStockWidthFrameMachine.step c)
  | .choose f c => .choose f (RecipeStockChooserMachine.step c)

def start (level cap : Word) : Config := .decode cap (RecipeBinaryToUnaryMachine.start level)

def result : Config → Option Tape
  | .choose _ c => RecipeStockChooserMachine.result c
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

theorem decode_lift (x : Word) (k : ℕ) (q z : Decode) (h : RecipeBinaryToUnaryMachine.Within k q z) :
    Within k (.decode x q) (.decode x z) := by
  obtain ⟨i,hi,he⟩ := h
  let stop : Decode → Prop := fun c => ∃ b n, c=.decode b ⟨.done,[],n,[]⟩
  have h := lift (.decode x) RecipeBinaryToUnaryMachine.run RecipeBinaryToUnaryMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨b,n,rfl⟩; rfl)
    (by
      intro c hc
      cases c with
      | wire q => rfl
      | decode b q =>
        rcases q with ⟨pc,i,n,r⟩
        cases pc <;> try rfl
        cases i <;> cases r <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) i q z he
  obtain ⟨l,hl,eq⟩ := h
  exact ⟨l,hl.trans hi,eq⟩

theorem padding_lift (b x : Word) (k : ℕ) (q z : Padding) (h : RecipeStockWidthPaddingMachine.Within k q z) :
    Within k (.padding b x q) (.padding b x z) := by
  obtain ⟨i,hi,he⟩ := h
  have h := lift (.padding b x) RecipeStockWidthPaddingMachine.run RecipeStockWidthPaddingMachine.step
    (fun c => ∃ p sq r w, c=.done p sq r w) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨p,sq,r,w,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,rfl⟩)) i q z he
  obtain ⟨l,hl,eq⟩ := h
  exact ⟨l,hl.trans hi,eq⟩

theorem frame_lift (p : Parked) (l : Tape) (k : ℕ) (q z : Frame)
    (h : RecipeStockWidthFrameMachine.run k q=z) : Within k (.frame p l q) (.frame p l z) := by
  let stop : Frame → Prop := fun c => ∃ t x, c=⟨.done,[],[],[],t,x⟩
  refine lift (.frame p l) RecipeStockWidthFrameMachine.run RecipeStockWidthFrameMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨t,x,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,a,b,c,t,x⟩
    cases pc <;> try rfl
    cases a <;> cases b <;> cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem choose_run (p : Parked) (k : ℕ) (q : Choice) :
    run k (.choose p q)=.choose p (RecipeStockChooserMachine.run k q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => exact ih _

def price (s L R : ℕ) := RecipeBinaryToUnaryMachine.price s L+
  RecipeStockWidthPaddingMachine.price L+
  RecipeStockWidthFrameMachine.price (inputLength R) (96*L^2+13)+
  RecipeStockChooserMachine.price (W L R) L L+3

theorem physical_binary_chooser_frame {s L R : ℕ} (h : L<2^s) :
    ∃ k≤price s L R, ∃ p,
      run k (start (bits s L) (bits (inputLength R) R))=
        .choose p (.done (List.replicate (chooseDigit (testStock L R) L).1 ())
          (List.replicate (W L R) false) (bits (W L R) R)) := by
  let l := List.replicate L ()
  let ell := inputLength R
  let w := W L R
  let b := bits s L
  let x := bits ell R
  let sq := List.replicate (L^2) ()
  let r := List.replicate 96 ()
  let p : Parked := ⟨b,[()],l,sq,r⟩
  let padding := List.replicate (96*L^2+13) ()
  let t := List.replicate w false
  have h0 := decode_lift x _ _ _ (RecipeBinaryToUnaryMachine.physical_binary_to_unary h)
  have e0 : step (.decode x (.decode b ⟨.done,[],l,[]⟩))=.padding b x (.seed l) := rfl
  have h1 := padding_lift b x _ _ _ (RecipeStockWidthPaddingMachine.physical_padding L)
  have e1 : step (.padding b x (.done ⟨[()],l,l⟩ sq r padding))=
    .frame p l (RecipeStockWidthFrameMachine.start x padding) := rfl
  have h2 := frame_lift p l _ _ _ (RecipeStockWidthFrameMachine.physical_source_W L R)
  have e2 : step (.frame p l ⟨.done,[],[],[],t,bits w R⟩)=.choose p (.ready l t (bits w R)) := rfl
  obtain ⟨k,hk,he⟩ := RecipeStockChooserMachine.physical_choose L R L (le_refl _) t (List.length_replicate ..)
  have h3 : Within (RecipeStockChooserMachine.price w L L) (.choose p (.ready l t (bits w R)))
      (.choose p (.done (List.replicate (chooseDigit (testStock L R) L).1 ()) t (bits w R))) :=
    ⟨k,hk,by rw [choose_run,he]⟩
  obtain ⟨i,hi,hi'⟩ := join (join (join (join (join (join h0 (one e0)) h1) (one e1)) h2) (one e2)) h3
  refine ⟨i,?_,p,hi'⟩
  unfold price
  change i≤RecipeBinaryToUnaryMachine.price s L+RecipeStockWidthPaddingMachine.price L+
    RecipeStockWidthFrameMachine.price (inputLength R) (96*L^2+13)+RecipeStockChooserMachine.price w L L+3
  omega

theorem physical_binary_chooser {s L R : ℕ} (h : L<2^s) :
    ∃ k≤price s L R, result (run k (start (bits s L) (bits (inputLength R) R)))=
      some (List.replicate (chooseDigit (testStock L R) L).1 ()) := by
  obtain ⟨i,hi,p,he⟩ := physical_binary_chooser_frame (R := R) h
  exact ⟨i,hi,by rw [he]; rfl⟩

theorem physical_source_binary_chooser (A R s : ℕ) (h : lastLevel A R+1<2^s) :
    let L := lastLevel A R+1
    ∃ k≤price s L R, result (run k (start (bits s L) (bits (inputLength R) R)))=
      some (List.replicate (depth A R) ()) := by
  let L := lastLevel A R+1
  obtain ⟨k,hk,he⟩ := physical_binary_chooser (R := R) h
  refine ⟨k,hk,he.trans ?_⟩
  exact congrArg (fun n => some (List.replicate n ())) (plannedDepth_spec A R).1

end Patience.Orders.Query.RecipeBinaryStockChooser
