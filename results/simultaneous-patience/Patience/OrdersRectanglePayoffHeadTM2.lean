module
public import Patience.OrdersRectanglePreparedGeometryFinite

/-! # Payoff head with literal charged template narrowing

The unified raw head dispatches a simple result or emits the geometry
ABI with the real wide template shortened by one checked pop. The
independent geometry stage never modifies the template. The separate
parked template is neither copied into nor substituted for this owner.
Each terminal state literally halts in this standalone machine and can
therefore link into an enclosing executable controller. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePayoffHeadTM2
open Turing Function Patience.TourBorder Patience.Orders.Binary
open Patience.Orders.Binary.StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls Bounded)
open RectanglePreparedGeometryTM2 (simple simpleWord link_output outputReady templateKey)

abbrev Head := RectanglePreparedGeometryTM2.Phase
abbrev Bank := RectanglePreparedGeometryTM2.Bank
abbrev Alphabet := RectanglePreparedGeometryTM2.Alphabet
abbrev Register := RectanglePreparedGeometryTM2.Register
abbrev Stacks := RectanglePreparedGeometryTM2.Stacks
abbrev K := RecipeLabelTM2.Kind

inductive Phase
  | head (q : Head)
  | small (b : Bool)
  | large (side : Bool) (row col : K)
  | bad
instance : Inhabited Phase := ⟨.head default⟩
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def identity : Layout Alphabet Alphabet := ⟨⟨id,fun _ _ e => e⟩,fun _ => Equiv.refl _⟩

def machine (A : ℕ) : Phase → Stmt
  | .head (.raw (.raw (.raw (.fallback (.done b))))) => .goto (fun _ => .small b)
  | .head (.geo (.number side (.done row col))) =>
    .pop templateKey (fun _ b => b) (.goto (fun
      | some false => .large side row col
      | _ => .bad))
  | .head q => relocate identity Phase.head (fun _ => .bad) (RectanglePreparedGeometryTM2.machine A q)
  | .small _ | .large _ _ _ | .bad => .halt

def input (w m n rank q i j : ℕ) (v : Register) : Cfg :=
  let x := RectanglePreparedGeometryTM2.input w m n rank q i j v
  ⟨x.l.map Phase.head,v,x.stk⟩

def price (A w : ℕ) :=
  max (116*w+368) (RectanglePreparedGeometryTM2.price A w)+1

def trim (s : Stacks) (w : ℕ) : Stacks := update s templateKey (List.replicate w false)

theorem stack_calls (A : ℕ) (q : Phase) : stackCalls (machine A q)≤max (A+1) 14 := by
  cases q with
  | head q =>
    cases q with
    | raw q =>
      cases q with
      | raw q =>
        cases q with
        | raw q =>
          cases q with
          | fallback q =>
            cases q <;> first | (simp only [machine,relocate_calls]; exact RectanglePreparedGeometryTM2.stack_calls A _) |
              exact Nat.zero_le _
          | _ => simp only [machine,relocate_calls]; exact RectanglePreparedGeometryTM2.stack_calls A _
        | _ => simp only [machine,relocate_calls]; exact RectanglePreparedGeometryTM2.stack_calls A _
      | _ => simp only [machine,relocate_calls]; exact RectanglePreparedGeometryTM2.stack_calls A _
    | geo q =>
      cases q with
      | number b q =>
        cases q <;> first | (simp only [machine,relocate_calls]; exact RectanglePreparedGeometryTM2.stack_calls A _) |
          (change 1≤max (A+1) 14;omega)
      | _ => simp only [machine,relocate_calls]; exact RectanglePreparedGeometryTM2.stack_calls A _
    | _ => simp only [machine,relocate_calls]; exact RectanglePreparedGeometryTM2.stack_calls A _
  | _ => exact Nat.zero_le _

private theorem code (A : ℕ) (q : Head) (h : ¬outputReady q) :
    machine A (.head q)=relocate identity Phase.head (fun _ => .bad)
      (RectanglePreparedGeometryTM2.machine A q) := by
  cases q with
  | raw q =>
    cases q with
    | raw q =>
      cases q with
      | raw q =>
        cases q with
        | fallback q => cases q <;> first | rfl | exact False.elim (h trivial)
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | geo q =>
    cases q with
    | number b q => cases q <;> first | rfl | exact False.elim (h trivial)
    | _ => rfl
  | _ => rfl

private theorem project_id (s : Stacks) : project identity s=s := by
  funext k
  change List.map id _=_
  exact List.map_id _

private theorem lift_head (A w m n rank q i j : ℕ) (v : Register)
    {k : ℕ} {z : Register} {b : Head} {s : Stacks} (hb : outputReady b)
    (H : Ticks (TM2.step (RectanglePreparedGeometryTM2.machine A)) k
      (RectanglePreparedGeometryTM2.input w m n rank q i j v) ⟨some b,z,s⟩) :
    Ticks (TM2.step (machine A)) k (input w m n rank q i j v) ⟨some (.head b),z,s⟩ := by
  have R : Related identity Phase.head (fun _ => .bad)
      (RectanglePreparedGeometryTM2.input w m n rank q i j v) (input w m n rank q i j v) :=
    ⟨rfl,rfl,project_id _⟩
  obtain ⟨u,U,U',_⟩ := link_output A identity Phase.head (fun _ => .bad) (machine A) (code A) hb H R
  rw [project_id] at U'
  rwa [U'] at U

theorem narrow_once (A w : ℕ) (b : Bool) (row col : K) (v : Register) (s : Stacks)
    (h : s templateKey=List.replicate (w+1) false) :
    Ticks (TM2.step (machine A)) 1 ⟨some (.head (.geo (.number b (.done row col)))),v,s⟩
      ⟨some (.large b row col),some false,trim s w⟩ := by
  apply ticks_one
  simp only [TM2.step,machine,TM2.stepAux,h,List.replicate_succ,trim,List.head?_cons,List.tail_cons]

theorem narrow_template (s : Stacks) (w : ℕ) : trim s w templateKey=List.replicate w false :=
  update_self _ _ _
theorem narrow_frame (s : Stacks) (w : ℕ) (k : Bank) (h : k≠templateKey) : trim s w k=s k :=
  update_of_ne h _ _

theorem encoded_small {A w m n rank q i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<2^w) (hj : j<2^w)
    (hs : (¬ i < min m n) ∨ (¬ j < min m n) ∨ (¬ (23≤min m n-rank+1))) (v : Register) :
    ∃ k≤price A w, ∃ z b s, Ticks (TM2.step (machine A)) k (input w m n rank q i j v)
      ⟨some (.small b),z,s⟩ ∧ simpleWord b s=bits w (rectPayoff A m n rank q i j) := by
  obtain ⟨k,hk,z,b,s,H,HO⟩ :=
    RectanglePreparedGeometryTM2.encoded_simple (A := A) hm hn hk hi hj hs v
  have I := lift_head A w m n rank q i j v (show outputReady (simple b) from trivial) H
  have H' := hk.trans (le_max_left _ (RectanglePreparedGeometryTM2.price A w))
  exact ⟨k+1,Nat.add_le_add_right H' _,z,b,s,ticks_join I (ticks_one rfl),HO⟩

theorem large_geometry {A w m n rank i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hp : 0<rank) (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1)
    (q : ℕ) (v : Register) :
    let N := min m n
    let R := Query.cap (N-rank+1)
    let W := W (lastLevel A R+1) R
    let r := width (recipe A R)
    let p := RecipeNumberedGeometryMachine.pads N r
    let hfit : r*r+r+3≤N := (side_fits A (N-rank+1) (by omega)
      (RectangleRawPreparedTM2.cap_positive hL)).trans (by omega)
    ∃ k≤price A w, ∃ b row col s, Ticks (TM2.step (machine A)) k (input w m n rank q i j v)
      ⟨some (.large b row col),some false,s⟩ ∧
      RectanglePreparedGeometryTM2.result s=bits (inputLength r) r ∧
      RectanglePreparedGeometryTM2.prepared s=TensorStreamMachine.prepared W (recipe A R) ∧
      (RectanglePreparedGeometryTM2.prepared s).length≤ChosenPreparedStreamTM2.sizeBound A (w+8) ∧
      s templateKey=List.replicate W false ∧
      RectanglePreparedGeometryTM2.original s=List.replicate W false ∧
      (project RectanglePreparedGeometryTM2.geoLayout s) (.raw .order)=bits w r ∧
      (project RectanglePreparedGeometryTM2.geoLayout s) (.raw .q)=bits w q ∧
      RecipeRawNumberedGeometryTM2.rowAction b row (project RectanglePreparedGeometryTM2.geoLayout s)=RecipeLabelMachine.encode w
        (rawAction ((actionIndex (r-1) p).symm
          ((⟨i,hi⟩ : Fin N).cast (RecipeNumberedGeometryMachine.exact_size (width_pos _) hfit).symm))) ∧
      RecipeRawNumberedGeometryTM2.colAction b col (project RectanglePreparedGeometryTM2.geoLayout s)=RecipeLabelMachine.encode w
        (rawAction ((actionIndex (r-1) p).symm
          ((⟨j,hj⟩ : Fin N).cast (RecipeNumberedGeometryMachine.exact_size (width_pos _) hfit).symm))) ∧
      (∀ k : RectangleFrontTM2.Bank, s (.inl (RectanglePreparedGeometryTM2.frontKey k))=RectangleFrontTM2.owned
        (bits w m) (bits w n) (bits w rank) (bits w q) (bits w i) (bits w j) k) := by
  intro N R W r p hfit
  obtain ⟨k,hk,z,b,row,col,s,H,HO,HP,HS,HT,HOrig,HR,HQ,HRow,HCol,HF⟩ :=
    RectanglePreparedGeometryTM2.encoded_large_geometry (A := A) hm hn ‹rank<2^w› hp hi hj hL q v
  have I := lift_head A w m n rank q i j v (show outputReady (.geo (.number b (.done row col))) from trivial) H
  have hK := hk.trans (le_max_right (116*w+368) _)
  have hG : project RectanglePreparedGeometryTM2.geoLayout (trim s W)=
      project RectanglePreparedGeometryTM2.geoLayout s := by
    funext k
    unfold project
    rw [narrow_frame]
    cases k with
    | numbered => intro e;cases e
    | raw x => cases x <;> decide
  refine ⟨k+1,Nat.add_le_add_right hK _,b,row,col,trim s W,ticks_join I (narrow_once A W b row col z s HT),?_,
    ?_,?_,narrow_template s W,?_,?_,?_,?_,?_,?_⟩
  · unfold RectanglePreparedGeometryTM2.result
    rwa [narrow_frame _ _ _ (by decide)]
  · unfold RectanglePreparedGeometryTM2.prepared
    rwa [narrow_frame _ _ _ (by decide)]
  · unfold RectanglePreparedGeometryTM2.prepared
    rwa [narrow_frame _ _ _ (by decide)]
  · unfold RectanglePreparedGeometryTM2.original
    rwa [narrow_frame _ _ _ (by decide)]
  · rwa [hG]
  · rwa [hG]
  · rwa [hG]
  · rwa [hG]
  · intro k'
    rw [narrow_frame _ _ _ (by cases k' <;> decide)]
    exact HF k'


instance phaseFinite : Finite Phase := by
  let f : Phase → Head ⊕ Bool ⊕ (Bool × K × K) ⊕ Unit
    | .head q => .inl q
    | .small b => .inr (.inl b)
    | .large b r c => .inr (.inr (.inl (b,r,c)))
    | .bad => .inr (.inr (.inr ()))
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f])

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite _

theorem initial_bound (w m n rank q i j : ℕ) (v : Register) :
    Bounded (input w m n rank q i j v).stk w :=
  RectanglePreparedGeometryTM2.initial_bound _ _ _ _ _ _ _ _

/-- Only the finite active boundary is changed by a caller; the actual
unified head, including the template pop, runs unchanged up to it. -/
theorem lift_to_core {J Δ : Type} {Γ : J → Type} [DecidableEq J]
    (A : ℕ) (e : Layout Alphabet Γ) (tag : Phase → Δ) (finish : Register → Δ)
    (parent : Δ → TM2.Stmt Γ Δ Register)
    (code' : ∀ q, (∃ h, q=.head h) → parent (tag q)=relocate e tag finish (machine A q))
    {n : ℕ} {a : Cfg} {p : Phase} {v : Register} {s : Stacks}
    (h : Ticks (TM2.step (machine A)) n a ⟨some p,v,s⟩)
    {x : TM2.Cfg Γ Δ Register} (hx : Related e tag finish a x) :
    ∃ t, Ticks (TM2.step parent) n x ⟨some (tag p),v,t⟩ ∧
      project e t=s ∧ (∀ j, (∀ k, j≠e.slot k) → t j=x.stk j) := by
  apply StackActiveRelocate.active_to_next e tag finish (machine A) parent _ h hx
  intro q v s hq
  cases q with
  | head q => exact code' _ ⟨_,rfl⟩
  | _ => cases hq

end Patience.Orders.Query.RectanglePayoffHeadTM2
