module
public import Patience.OrdersRectanglePreparedGeometryLinker

/-! # Simple result of the exact same rectangle controller

The actual zero/value/identity branch is executed by the very same
standard machine that produces prepared geometry on the large branch.
Its finite result selector refers to an actual assembled Boolean word
or the original quantum word; no copy or decoding is charged for
naming an owner. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePreparedGeometryTM2
open Turing Patience.Orders.Binary
open Patience.Orders.Binary.StackLinker
open ConditionalTM2 (Ticks)

abbrev simple (b : Bool) : Phase := .raw (.raw (.raw (.fallback (.done b))))
abbrev simpleBank (k : RectangleRawSimpleTM2.Bank) : Bank := .inl (.raw (.raw k))
abbrev outputBank (b : Bool) : Bank :=
  simpleBank (RectangleRawSimpleTM2.fallbackSlot (RectangleFallbackTM2.outputBank b))
def simpleWord (b : Bool) (s : Stacks) : List Bool :=
  s (outputBank b)

private theorem cap_code (q : RectangleRawSimpleTM2.Phase) (v : Register) (s : RectangleRawCapTM2.Stacks)
    (h : (TM2.stepAux (RectangleRawSimpleTM2.machine q) v (project RectangleRawCapTM2.rawLayout s)).l.isSome) :
    RectangleRawCapTM2.machine (.raw q)=relocate RectangleRawCapTM2.rawLayout RectangleRawCapTM2.Phase.raw
      (fun _ => .bad) (RectangleRawSimpleTM2.machine q) := by
  cases q <;> first | rfl | cases h

private theorem prepare_code (A : ℕ) (q : RectangleRawCapTM2.Phase) (v : Register) (s : RectangleRawPreparedTM2.Stacks)
    (h : (TM2.stepAux (RectangleRawCapTM2.machine q) v (project RectangleRawPreparedTM2.rawLayout s)).l.isSome) :
    RectangleRawPreparedTM2.machine A (.raw q)=relocate RectangleRawPreparedTM2.rawLayout RectangleRawPreparedTM2.Phase.raw
      (fun _ => .bad) (RectangleRawCapTM2.machine q) := by
  cases q with
  | cap b q => cases q <;> first | rfl | cases h
  | _ => rfl

private theorem geometry_code (A : ℕ) (q : RectangleRawPreparedTM2.Phase) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (RectangleRawPreparedTM2.machine A q) v (project rawLayout s)).l.isSome) :
    machine A (.raw q)=relocate rawLayout Phase.raw (fun _ => .invalid) (RectangleRawPreparedTM2.machine A q) := by
  cases q <;> first | rfl | cases h

private theorem startup_cap (w m n rank q i j : ℕ) (v : Register) :
    Related RectangleRawCapTM2.rawLayout RectangleRawCapTM2.Phase.raw (fun _ => .bad)
      (RectangleRawSimpleTM2.rawInput w m n rank q i j v) (RectangleRawCapTM2.input w m n rank q i j v) := by
  refine ⟨rfl,rfl,?_⟩
  funext k
  change List.map id _=_
  exact List.map_id _

private theorem startup_prepare (w m n rank q i j : ℕ) (v : Register) :
    Related RectangleRawPreparedTM2.rawLayout RectangleRawPreparedTM2.Phase.raw (fun _ => .bad)
      (RectangleRawCapTM2.input w m n rank q i j v) (RectangleRawPreparedTM2.input w m n rank q i j v) := by
  refine ⟨rfl,rfl,?_⟩
  funext k
  change List.map id _=_
  exact List.map_id _

private theorem startup_geometry (w m n rank q i j : ℕ) (v : Register) :
    Related rawLayout Phase.raw (fun _ => .invalid)
      (RectangleRawPreparedTM2.input w m n rank q i j v) (input w m n rank q i j v) := by
  refine ⟨rfl,rfl,?_⟩
  funext k
  change List.map id _=_
  exact List.map_id _

theorem encoded_simple {A w m n rank q i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<2^w) (hj : j<2^w)
    (hs : (¬ i < min m n) ∨ (¬ j < min m n) ∨ (¬ (23≤min m n-rank+1))) (v : Register) :
    ∃ k≤116*w+368, ∃ z b s, Ticks (TM2.step (machine A)) k (input w m n rank q i j v)
      ⟨some (simple b),z,s⟩ ∧ simpleWord b s=bits w (rectPayoff A m n rank q i j) := by
  obtain ⟨mode,_,k,hk,z,H,HO⟩ :=
    RectangleRawSimpleTM2.raw_simple_payoff (A := A) hm hn hk hi hj hs v
  obtain ⟨a,U,UP,_⟩ := StackActiveRelocate.active_to_next RectangleRawCapTM2.rawLayout
    RectangleRawCapTM2.Phase.raw (fun _ => .bad)
    RectangleRawSimpleTM2.machine RectangleRawCapTM2.machine cap_code H (startup_cap w m n rank q i j v)
  obtain ⟨b,V,VP,_⟩ := StackActiveRelocate.active_to_next RectangleRawPreparedTM2.rawLayout
    RectangleRawPreparedTM2.Phase.raw (fun _ => .bad)
    RectangleRawCapTM2.machine (RectangleRawPreparedTM2.machine A) (prepare_code A) U
    (startup_prepare w m n rank q i j v)
  obtain ⟨c,Z,ZP,_⟩ := StackActiveRelocate.active_to_next rawLayout Phase.raw (fun _ => .invalid)
    (RectangleRawPreparedTM2.machine A) (machine A) (geometry_code A) V (startup_geometry w m n rank q i j v)
  let key := RectangleRawSimpleTM2.selectedOutputBank mode
  have a' := congrFun UP key
  have b' := congrFun VP (.raw key)
  have c' := congrFun ZP (.raw (.raw key))
  change List.map id _=_ at a' b' c'
  rw [List.map_id] at a' b' c'
  exact ⟨k,hk,z,_,c,Z,c'.trans (b'.trans (a'.trans HO))⟩

def outputReady : Phase → Prop
  | .raw (.raw (.raw (.fallback (.done _)))) => True
  | q => ready q

inductive Closed : Option Phase → Prop
  | halt : Closed none
  | invalid : Closed (some .invalid)
  | geometry : Closed (some (.geo .invalid))
  | prepared : Closed (some (.raw .bad))
  | cap : Closed (some (.raw (.raw .bad)))
  | raw : Closed (some (.raw (.raw (.raw .bad))))

private theorem closed_step (A : ℕ) {a b : Cfg} (ha : Closed a.l)
    (h : TM2.step (machine A) a=some b) : Closed b.l := by
  rcases a with ⟨q,v,s⟩
  change Closed q at ha
  cases ha with
  | halt => cases h
  | invalid =>
    have E : b=⟨none,v,s⟩ := (Option.some.inj h).symm
    rw [E];exact .halt
  | geometry =>
    have E : b=⟨some .invalid,v,s⟩ := (Option.some.inj h).symm
    rw [E];exact .invalid
  | prepared =>
    have E : b=⟨some .invalid,v,s⟩ := (Option.some.inj h).symm
    rw [E];exact .invalid
  | cap =>
    have E : b=⟨some (.raw .bad),v,s⟩ := (Option.some.inj h).symm
    rw [E];exact .prepared
  | raw =>
    have E : b=⟨some (.raw (.raw .bad)),v,s⟩ := (Option.some.inj h).symm
    rw [E];exact .cap

private theorem closed_run (A : ℕ) {a b : Cfg} {n : ℕ} (ha : Closed a.l)
    (h : Ticks (TM2.step (machine A)) n a b) : Closed b.l := by
  induction h with
  | nil => exact ha
  | cons h _ ih => exact ih (closed_step A ha h)

private theorem closed_excludes {q : Phase} (h : Closed (some q)) : ¬outputReady q := by
  cases h <;> exact id

theorem output_ready_cases {q : Phase} (h : outputReady q) :
    (∃ b,q=simple b) ∨ (∃ b row col, q=.geo (.number b (.done row col))) := by
  cases q with
  | raw q =>
    cases q with
    | raw q =>
      cases q with
      | raw q =>
        cases q with
        | fallback q => cases q <;> first | exact Or.inl ⟨_,rfl⟩ | cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | geo q =>
    cases q with
    | number b q => cases q <;> first | exact Or.inr ⟨_,_,_,rfl⟩ | cases h
    | _ => cases h
  | _ => cases h

theorem output_sink (A : ℕ) (q : Phase) (v : Register) (s : Stacks) (n : ℕ) (z : Cfg)
    (hq : outputReady q) (hz : ∃ l, z.l=some l ∧ outputReady l) :
    ¬Ticks (TM2.step (machine A)) (n+1) ⟨some q,v,s⟩ z := by
  intro H
  obtain ⟨l,hl,hO⟩ := hz
  cases H with
  | cons h h' =>
    rcases output_ready_cases hq with ⟨b,rfl⟩ | ⟨b,row,col,rfl⟩
    · have E : _ = (⟨some (.raw (.raw (.raw .bad))),v,s⟩ : Cfg) := (Option.some.inj h).symm
      rw [E] at h'
      have C := closed_run A (show Closed (some (.raw (.raw (.raw .bad)))) from .raw) h'
      rw [hl] at C
      exact closed_excludes C hO
    · have E : _ = (⟨some (.geo .invalid),v,s⟩ : Cfg) := (Option.some.inj h).symm
      rw [E] at h'
      have C := closed_run A (show Closed (some (.geo .invalid)) from .geometry) h'
      rw [hl] at C
      exact closed_excludes C hO

theorem link_output {J Δ : Type} {Ω : J → Type} [DecidableEq J]
    (A : ℕ) (e : Layout Alphabet Ω) (tag : Phase → Δ) (finish : Register → Δ)
    (parent : Δ → TM2.Stmt Ω Δ Register)
    (code : ∀ q, ¬outputReady q → parent (tag q)=relocate e tag finish (machine A q))
    {n : ℕ} {a : Cfg} {p : Phase} {v : Register} {s : Stacks} (hp : outputReady p)
    (h : Ticks (TM2.step (machine A)) n a ⟨some p,v,s⟩)
    {x : TM2.Cfg Ω Δ Register} (hx : Related e tag finish a x) :
    ∃ t, Ticks (TM2.step parent) n x ⟨some (tag p),v,t⟩ ∧
      project e t=s ∧ (∀ j, (∀ k, j≠e.slot k) → t j=x.stk j) := by
  obtain ⟨⟨q,r,t⟩,R,⟨Q,V,S⟩,F⟩ := StackActiveSinkLink.run e tag finish (machine A) parent outputReady code
    (output_sink A) h ⟨_,rfl,hp⟩ hx
  change q=some (tag p) at Q
  change r=v at V
  change project e t=s at S
  subst q
  subst r
  exact ⟨t,R,S,F⟩

end Patience.Orders.Query.RectanglePreparedGeometryTM2
