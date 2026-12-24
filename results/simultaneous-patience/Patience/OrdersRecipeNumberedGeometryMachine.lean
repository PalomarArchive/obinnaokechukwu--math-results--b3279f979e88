module
public import Patience.OrdersRecipeGeometryShapeCopies

/-! # Exact physical square geometry and two numbered actions
Actual bodyShapeRun computes the shared geometry. Physical fan-out creates
distinct inputs for both label runs. Terminal encoded output words are
moved out of the actual owning banks before the originals are parked. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeNumberedGeometryMachine

open Patience.Orders.Binary Patience.TourBorder
abbrev Word := List Bool
abbrev Action := RecipeLabelMachine.Encoded
abbrev Label := RecipeLabelMachine.Config
abbrev Body := RecipeSquareShapeMachine.Config
abbrev Copies := RecipeGeometryShapeCopies.Config
abbrev Shape := RecipeLabelMachine.Shape

structure Saved where
  shape : RecipeSquareShapeMachine.After
  order : CapArithmeticMachine.Result
deriving DecidableEq, Repr

structure Output where
  order : Word
  row : Action
  col : Action
deriving DecidableEq, Repr

inductive Config
  | shape (i j : Word) (c : Body)
  | copies (f : Saved) (i j : Word) (c : Copies)
  | row (f : Saved) (r : Word) (s : Shape) (j : Word) (c : Label)
  | column (f : Saved) (r : Word) (x : Action) (row : Label) (c : Label)
  | done (f : Saved) (row col : Label) (out : Output)
deriving DecidableEq, Repr

abbrev Control := RecipeSquareShapeMachine.Control ⊕ (RecipeGeometryShapeCopies.Control ⊕
  ((Bool × RecipeLabelMachine.Control) ⊕ Unit))

def control : Config → Control
  | .shape _ _ c => .inl (RecipeSquareShapeMachine.control c)
  | .copies _ _ _ c => .inr (.inl (RecipeGeometryShapeCopies.control c))
  | .row _ _ _ _ c => .inr (.inr (.inl (false,RecipeLabelMachine.control c)))
  | .column _ _ _ _ c => .inr (.inr (.inl (true,RecipeLabelMachine.control c)))
  | .done .. => .inr (.inr (.inr ()))

def take : Label → Option (Action × Label)
  | t@(.prefix _ (.out _)) => some (.outside,t)
  | t@(.prefix _ (.left ..)) => some (.left,t)
  | .branch p (.pin f z) => some (.pin z.left,.branch p (.pin f {z with left := []}))
  | .branch p (.pad f z) => some (.pad z.left,.branch p (.pad f {z with left := []}))
  | t@(.branch _ (.right ..)) => some (.right,t)
  | .grid p f (.done z) =>
    some (.grid z.row z.group,.grid p f (.done {z with row := [], group := []}))
  | _ => none

def step : Config → Config
  | .shape i j (.done f k) =>
      let s : Shape := ⟨k.source,f.square,f.padding.out⟩
      let p : Saved := ⟨{f with square := [],padding := {f.padding with out := []}},{k with source := []}⟩
      .copies p i j (RecipeGeometryShapeCopies.start s)
  | .shape i j c => .shape i j (RecipeSquareShapeMachine.step c)
  | .copies f i j (.done r x y) =>
      .row f r y j (RecipeLabelMachine.start x.order x.square x.padding i)
  | .copies f i j c => .copies f i j (RecipeGeometryShapeCopies.step c)
  | .row f r s j c =>
    match take c with
    | some (x,a) => .column f r x a (RecipeLabelMachine.start s.order s.square s.padding j)
    | none => .row f r s j (RecipeLabelMachine.step c)
  | .column f r x a c =>
    match take c with
    | some (y,b) => .done f a b ⟨r,x,y⟩
    | none => .column f r x a (RecipeLabelMachine.step c)
  | q => q

def start (N r i j : Word) : Config := .shape i j (RecipeSquareShapeMachine.start N r)

def result : Config → Option Output
  | .done _ _ _ o => some o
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

theorem take_result (c : Label) : (take c).map Prod.fst=RecipeLabelMachine.result c := by
  cases c <;> rename_i c <;> cases c <;> rfl

theorem returned_action (c : Label) (x : Action) (h : RecipeLabelMachine.result c=some x) :
    ∃ out, take c=some (x,out) := by
  have e := take_result c
  rw [h] at e
  cases ht : take c with
  | none => simp [ht] at e
  | some r =>
    obtain ⟨y,z⟩ := r
    simp only [ht,Option.map_some,Option.some.injEq] at e
    subst y
    exact ⟨z,rfl⟩

theorem terminal_stable (c : Label) (hc : (take c).isSome=true) : RecipeLabelMachine.step c=c := by
  cases c <;> rename_i c <;> cases c <;> simp [take] at hc <;> rfl

theorem shape_lift (i j : Word) {n : ℕ} {x z : Body} (h : RecipeSquareShapeMachine.Within n x z) :
    Within n (.shape i j x) (.shape i j z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.shape i j) RecipeSquareShapeMachine.run RecipeSquareShapeMachine.step
    (fun c => ∃ a b, c=.done a b) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨a,b,rfl⟩;rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) k x z he)

theorem copies_lift (f : Saved) (i j : Word) {n : ℕ} {x z : Copies}
    (h : RecipeGeometryShapeCopies.Within n x z) : Within n (.copies f i j x) (.copies f i j z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.copies f i j) RecipeGeometryShapeCopies.run RecipeGeometryShapeCopies.step
    (fun c => ∃ a b c', c=.done a b c') (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨a,b,c',rfl⟩;rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)) k x z he)

theorem label_lift (f : Label → Config)
    (drive : ∀ c, (take c).isSome≠true → step (f c)=f (RecipeLabelMachine.step c))
    {n : ℕ} {x z : Label} (h : RecipeLabelMachine.Within n x z) : Within n (f x) (f z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift f RecipeLabelMachine.run RecipeLabelMachine.step
    (fun c => (take c).isSome=true) (fun _ => rfl) (fun _ _ => rfl) terminal_stable drive k x z he)

def pads (N r : ℕ) : ℕ := N-(r*r+r+3)

theorem exact_size {N r : ℕ} (hr : 0<r) (hfit : r*r+r+3≤N) :
    squareSize (r-1) (pads N r)=N := by
  unfold pads squareSize
  rw [show r-1+1=r by omega]
  omega

def price (u : ℕ) : ℕ :=
  RecipeSquareShapeMachine.price u+RecipeGeometryShapeCopies.price u+2*RecipeLabelMachine.price u+4

theorem physical_geometry {u N r : ℕ} (hr : 0<r) (hN : N<2^u) (hf : r*r+r+3≤N)
    (i j : Fin N) :
    ∃ z, Within (price u) (start (bits u N) (bits u r) (bits u i) (bits u j)) z ∧
      result z=some ⟨bits u r,
        RecipeLabelMachine.encode u (rawAction ((actionIndex (r-1) (pads N r)).symm (i.cast (exact_size hr hf).symm))),
        RecipeLabelMachine.encode u (rawAction ((actionIndex (r-1) (pads N r)).symm (j.cast (exact_size hr hf).symm)))⟩ := by
  let rs := bits u r
  let rr := bits u (r*r)
  let p := pads N r
  let ps := bits u p
  let is := bits u i
  let js := bits u j
  let b : RecipeSquareShapeMachine.After := ⟨rr,bits u (r*r+r),bits u 3,
    ⟨bits u N,bits u (r*r+r+3),ps,[],ps⟩⟩
  let k : CapArithmeticMachine.Result := ⟨rs,bits u 1,bits u (if r < 1 then r else r-1),[],bits u (r-1)⟩
  let s : Shape := ⟨rs,rr,ps⟩
  let par : Saved := ⟨{b with square := [],padding := {b.padding with out := []}},{k with source := []}⟩
  have H0 := shape_lift is js (RecipeSquareShapeMachine.physical_shape hN hf)
  have E0 : step (.shape is js (.done b k))=.copies par is js (RecipeGeometryShapeCopies.start s) := rfl
  have H1 := copies_lift par is js (RecipeGeometryShapeCopies.physical_shapeCopies u r (r*r) p)
  have E1 : step (.copies par is js (.done rs s s))=.row par rs s js
      (RecipeLabelMachine.start rs rr ps is) := rfl
  have hk : r-1+1=r := by omega
  have hR : r<2^u := by omega
  have hP : p<2^u := by unfold p pads;omega
  have hRR : r*r<2^u := by omega
  have h2 : 2<2^u := by omega
  let i' := i.cast (exact_size hr hf).symm
  let j' := j.cast (exact_size hr hf).symm
  obtain ⟨x,hx,ex⟩ := RecipeNumberedAction.physical_numbered_action i'
    (by rw [hk]) (by rwa [hk]) hP (i.isLt.trans hN) hRR h2
  obtain ⟨y,hy,ey⟩ := RecipeNumberedAction.physical_numbered_action j'
    (by rw [hk]) (by rwa [hk]) hP (j.isLt.trans hN) hRR h2
  rw [hk] at hx hy
  let a := RecipeLabelMachine.encode u (rawAction ((actionIndex (r-1) p).symm i'))
  let c := RecipeLabelMachine.encode u (rawAction ((actionIndex (r-1) p).symm j'))
  obtain ⟨x',tx⟩ := returned_action x a ex
  obtain ⟨y',ty⟩ := returned_action y c ey
  have E2 : step (.row par rs s js x)=.column par rs a x' (RecipeLabelMachine.start rs rr ps js) := by
    simp [step,tx,s]
  have E3 : step (.column par rs a x' y)=.done par x' y' ⟨rs,a,c⟩ := by simp [step,ty]
  have H2 := label_lift (.row par rs s js)
    (by intro c hc; cases e : take c with
        | none => simp [step,e]
        | some q => simp [e] at hc) hx
  have H3 := label_lift (.column par rs a x')
    (by intro c hc; cases e : take c with
        | none => simp [step,e]
        | some q => simp [e] at hc) hy
  exact ⟨_,widen (by unfold price;omega)
    (join (join (join (join (join (join (join H0 (one E0)) H1) (one E1)) H2) (one E2)) H3) (one E3)),rfl⟩

end Patience.Orders.Query.RecipeNumberedGeometryMachine
