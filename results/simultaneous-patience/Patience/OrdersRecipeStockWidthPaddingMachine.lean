module
public import Patience.OrdersRecipeWorkspaceTapeMachine

/-! # Actual unary padding count for the source stock workspace W
Make a physical second level tape, square the level with the metered
nested loop, then scale its real unary square by 96 rounds. Five-token
workspace slack is popped when necessary or supplemented by eight
paid pushes. No supplied square or padding tape. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeStockWidthPaddingMachine

abbrev Tape := List Unit
abbrev Loop := RecipeWorkspaceTapeMachine.Config

structure Held where
  unit : Tape
  level : Tape
  duplicate : Tape
deriving DecidableEq, Repr

inductive Config
  | seed (l : Tape)
  | copy (c : Loop)
  | trimCopy (left : Fin 6) (one l copy : Tape)
  | square (one : Tape) (c : Loop)
  | trimSquare (left : Fin 6) (p : Held) (square : Tape)
  | seedScale (left : Fin 97) (p : Held) (square scale : Tape)
  | scale (p : Held) (c : Loop)
  | pad (left : Fin 9) (p : Held) (square scale width : Tape)
  | done (p : Held) (square scale width : Tape)
deriving DecidableEq, Repr

abbrev Control := RecipeWorkspaceTapeMachine.Phase ⊕ (RecipeWorkspaceTapeMachine.Phase ⊕
  (RecipeWorkspaceTapeMachine.Phase ⊕ ((Fin 2 × Fin 6) ⊕ (Fin 97 ⊕ (Fin 9 ⊕ Bool)))))

def control : Config → Control
  | .copy c => .inl c.pc
  | .square _ c => .inr (.inl c.pc)
  | .scale _ c => .inr (.inr (.inl c.pc))
  | .trimCopy i _ _ _ => .inr (.inr (.inr (.inl (0,i))))
  | .trimSquare i _ _ => .inr (.inr (.inr (.inl (1,i))))
  | .seedScale i _ _ _ => .inr (.inr (.inr (.inr (.inl i))))
  | .pad i _ _ _ _ => .inr (.inr (.inr (.inr (.inr (.inl i)))))
  | .seed _ => .inr (.inr (.inr (.inr (.inr (.inr false)))))
  | .done _ _ _ _ => .inr (.inr (.inr (.inr (.inr (.inr true)))))

def step : Config → Config
  | .seed l => .copy (RecipeWorkspaceTapeMachine.start l [()])
  | .copy ⟨.done,l,u,[],[],d⟩ => .trimCopy 5 u l d
  | .copy c => .copy (RecipeWorkspaceTapeMachine.step c)
  | .trimCopy i u l d =>
    if h : i.val=0 then .square u (RecipeWorkspaceTapeMachine.start d l)
    else match d with
      | [] => .trimCopy i u l []
      | ()::ds => .trimCopy ⟨i.val-1,by omega⟩ u l ds
  | .square u ⟨.done,d,l,[],[],sq⟩ => .trimSquare 5 ⟨u,l,d⟩ sq
  | .square u c => .square u (RecipeWorkspaceTapeMachine.step c)
  | .trimSquare i p sq =>
    if h : i.val=0 then .seedScale 96 p sq []
    else match sq with
      | [] => .trimSquare i p []
      | ()::rs => .trimSquare ⟨i.val-1,by omega⟩ p rs
  | .seedScale i p sq s =>
    if h : i.val=0 then .scale p (RecipeWorkspaceTapeMachine.start sq s)
    else .seedScale ⟨i.val-1,by omega⟩ p sq (()::s)
  | .scale p ⟨.done,sq,s,[],[],w⟩ => .pad 8 p sq s w
  | .scale p c => .scale p (RecipeWorkspaceTapeMachine.step c)
  | .pad i p sq s w =>
    if h : i.val=0 then .done p sq s w
    else .pad ⟨i.val-1,by omega⟩ p sq s (()::w)
  | .done p sq s w => .done p sq s w

def result : Config → Option (Tape × Tape)
  | .done p _ _ w => some (p.level,w)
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

theorem copy_lift (k : ℕ) (q z : Loop) (h : RecipeWorkspaceTapeMachine.run k q=z) :
    Within k (.copy q) (.copy z) := by
  refine lift Config.copy RecipeWorkspaceTapeMachine.run RecipeWorkspaceTapeMachine.step
    (fun c => ∃ l r w, c=⟨.done,l,r,[],[],w⟩) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨l,r,w,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,l,r,a,b,w⟩
    cases pc <;> try rfl
    cases a <;> cases b <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)

theorem square_lift (u : Tape) (k : ℕ) (q z : Loop) (h : RecipeWorkspaceTapeMachine.run k q=z) :
    Within k (.square u q) (.square u z) := by
  refine lift (.square u) RecipeWorkspaceTapeMachine.run RecipeWorkspaceTapeMachine.step
    (fun c => ∃ l r w, c=⟨.done,l,r,[],[],w⟩) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨l,r,w,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,l,r,a,b,w⟩
    cases pc <;> try rfl
    cases a <;> cases b <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)

theorem scale_lift (p : Held) (k : ℕ) (q z : Loop) (h : RecipeWorkspaceTapeMachine.run k q=z) :
    Within k (.scale p q) (.scale p z) := by
  refine lift (.scale p) RecipeWorkspaceTapeMachine.run RecipeWorkspaceTapeMachine.step
    (fun c => ∃ l r w, c=⟨.done,l,r,[],[],w⟩) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨l,r,w,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,l,r,a,b,w⟩
    cases pc <;> try rfl
    cases a <;> cases b <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)

def price (L : ℕ) := RecipeWorkspaceTapeMachine.price L 1+RecipeWorkspaceTapeMachine.price L L+
  RecipeWorkspaceTapeMachine.price (L^2) 96+122

set_option maxRecDepth 2000 in
theorem physical_padding (L : ℕ) :
    Within (price L) (.seed (List.replicate L ()))
      (.done ⟨[()],List.replicate L (),List.replicate L ()⟩ (List.replicate (L^2) ())
        (List.replicate 96 ()) (List.replicate (96*L^2+13) ())) := by
  let l := List.replicate L ()
  let p : Held := ⟨[()],l,l⟩
  let s := List.replicate (L^2) ()
  let r := List.replicate 96 ()
  have e0 : step (.seed l)=.copy (RecipeWorkspaceTapeMachine.start l [()]) := rfl
  have h0 := copy_lift _ _ _ (RecipeWorkspaceTapeMachine.input L 1)
  rw [Nat.mul_one] at h0
  have e1 : run 7 (.copy ⟨.done,l,[()],[],[],List.replicate (L+5) ()⟩)=
    .square [()] (RecipeWorkspaceTapeMachine.start l l) := rfl
  have h1 := square_lift [()] _ _ _ (RecipeWorkspaceTapeMachine.input L L)
  rw [show L*L=L^2 by rw [pow_two]] at h1
  have e2 : run 7 (.square [()] ⟨.done,l,l,[],[],List.replicate (L^2+5) ()⟩)=.seedScale 96 p s [] := rfl
  have e3 : run 97 (.seedScale 96 p s [])=.scale p (RecipeWorkspaceTapeMachine.start s r) := rfl
  have h2 := scale_lift p _ _ _ (RecipeWorkspaceTapeMachine.input (L^2) 96)
  have e4 : run 10 (.scale p ⟨.done,s,r,[],[],List.replicate (L^2*96+5) ()⟩)=
      .done p s r (List.replicate (96*L^2+13) ()) := by
    rw [Nat.mul_comm 96]
    rfl
  have h := join (join (join (join (join (join (join (one e0) h0)
    (show Within 7 _ _ from ⟨7,le_rfl,e1⟩)) h1) (show Within 7 _ _ from ⟨7,le_rfl,e2⟩))
    (show Within 97 _ _ from ⟨97,le_rfl,e3⟩)) h2) (show Within 10 _ _ from ⟨10,le_rfl,e4⟩)
  have hp : 1+RecipeWorkspaceTapeMachine.price L 1+7+RecipeWorkspaceTapeMachine.price L L+7+97+
      RecipeWorkspaceTapeMachine.price (L^2) 96+10=price L := by unfold price; omega
  simpa only [hp,p,s,r,l] using h

end Patience.Orders.Query.RecipeStockWidthPaddingMachine
