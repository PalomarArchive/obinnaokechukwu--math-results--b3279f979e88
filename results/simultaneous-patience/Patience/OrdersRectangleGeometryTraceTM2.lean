module
public import Patience.OrdersRecipePreparedScoreHandoffTM2
public import Patience.OrdersRecipeTourRecordOwners
public import Patience.OrdersRectanglePayoffHeadTM2
public import Patience.OrdersRecipeTypedOracleTranscript

/-! # Existing raw geometry, paid score copies, and actual prepared trace

Only five finite input ports of the trace may name pre-existing geometry word
banks. All unmatched ports use distinct initially empty banks. The source
score copies use their own owners and remain framed during actual tracing. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleGeometryTraceTM2
open Turing Patience.TourBorder Patience.TourOracle Patience.Orders.Binary
open Patience.Orders.Binary.StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Head := RectanglePayoffHeadTM2.Bank
abbrev Geo := RecipeRawNumberedGeometryTM2.Bank
abbrev Copy := RecipePreparedActionCopiesTM2.Bank
abbrev Trace := RecipeTourTraceTM2.Bank
abbrev K := RecipeLabelTM2.Kind
abbrev Bank := Head ⊕ (Copy ⊕ Trace)
abbrev Register := RectanglePayoffHeadTM2.Register
abbrev Alphabet : Bank → Type
  | .inl k => RectanglePayoffHeadTM2.Alphabet k
  | .inr _ => Bool
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Action := RecipeLabelMachine.Encoded

set_option synthInstance.maxSize 8192 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Head ⊕ (Copy ⊕ Trace)))

inductive Phase
  | head (q : RectanglePayoffHeadTM2.Phase)
  | copy (side : Bool) (row col : K) (q : RecipePreparedActionCopiesTM2.Phase)
  | trace (side : Bool) (row col : K) (q : RecipeTourTraceTM2.Phase)
  | small (b : Bool)
  | done (side : Bool) (row col : K) (r : RecipeTourTraceTM2.Result)
  | invalid
instance : Inhabited Phase := ⟨.head default⟩
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

abbrev geoSlot (k : Geo) : Bank := .inl (RectanglePreparedGeometryTM2.geoSlot k)
abbrev quantum : Bank := geoSlot (.raw .q)
abbrev prepared : Bank := .inl RectanglePreparedGeometryTM2.streamKey
abbrev template : Bank := .inl RectanglePreparedGeometryTM2.templateKey
def headLayout : Layout RectanglePayoffHeadTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩
def copySlot : Copy → Bank
  | .geometry k => geoSlot k
  | k => .inr (.inl k)
def copyLayout : Layout RecipePreparedActionCopiesTM2.Alphabet Alphabet :=
  ⟨⟨copySlot,by
      intro k l h
      cases k <;> cases l
      · exact congrArg _ (RectanglePreparedGeometryTM2.geoLayout.slot.injective (Sum.inl_injective h))
      · cases h
      · cases h
      · cases h;rfl⟩,
    fun k => match k with
      | .geometry (.raw b) => by cases b <;> exact Equiv.refl Bool
      | .geometry (.numbered _) | .copies _ _ => Equiv.refl Bool⟩

inductive Port | order | row | group | rightRow | rightGroup deriving DecidableEq, Fintype

def fieldGeo (col : Bool) (k : RecipeLabelTM2.Bank) : Geo := .numbered (.label col k)
def firstUsed (col : Bool) : K → Option Geo
  | .grid => some (fieldGeo col .row)
  | .pin => some (fieldGeo col .gridTrial)
  | .pad => some (fieldGeo col .pinTrial)
  | _ => none
def secondUsed (col : Bool) : K → Option Geo
  | .grid => some (fieldGeo col .group)
  | _ => none
def port (a b : K) : Port → Option Geo
  | .order => some (.raw .order)
  | .row => firstUsed false a
  | .group => secondUsed false a
  | .rightRow => firstUsed true b
  | .rightGroup => secondUsed true b
def toPort : Trace → Option Port
  | .order => some .order | .row => some .row | .group => some .group
  | .rightRow => some .rightRow | .rightGroup => some .rightGroup
  | _ => none
def fromPort : Port → Trace
  | .order => .order | .row => .row | .group => .group
  | .rightRow => .rightRow | .rightGroup => .rightGroup
def selectedGeo (a b : K) (k : Trace) := (toPort k).bind (port a b)
theorem port_inj (a b : K) (u v : Port) (g : Geo)
    (hu : port a b u=some g) (hv : port a b v=some g) : u=v := by
  have h := hu.trans hv.symm
  have hn : (port a b u).isSome := by rw [hu];rfl
  clear hu hv g
  revert a b u v
  decide
private theorem recover_port (k : Trace) (p : Port) (h : toPort k=some p) : k=fromPort p := by
  cases k <;> cases p <;> simp_all [toPort,fromPort]
private theorem geo_inj (a b : K) (k l : Trace) (g : Geo)
    (hk : selectedGeo a b k=some g) (hl : selectedGeo a b l=some g) : k=l := by
  unfold selectedGeo at hk hl
  cases Hk : toPort k with
  | none => rw [Hk] at hk; cases hk
  | some p =>
    cases Hl : toPort l with
    | none => rw [Hl] at hl; cases hl
    | some q =>
      rw [Hk] at hk; rw [Hl] at hl
      have E := port_inj a b p q g hk hl
      exact (recover_port k p Hk).trans (E ▸ (recover_port l q Hl).symm)
def traceSlot (a b : K) (k : Trace) : Bank :=
  match selectedGeo a b k with
  | some g => geoSlot g
  | none => .inr (.inr k)

theorem boolGeo (g : Geo) : Alphabet (geoSlot g)=Bool := by
  cases g with
  | raw k => cases k <;> rfl
  | numbered => rfl
def traceLayout (a b : K) : Layout RecipeTourTraceTM2.Alphabet Alphabet :=
  ⟨⟨traceSlot a b,by
      intro k l h
      unfold traceSlot at h
      cases hk : selectedGeo a b k <;> cases hl : selectedGeo a b l <;> rw [hk,hl] at h
      · exact Sum.inr_injective (Sum.inr_injective h)
      · cases h
      · cases h
      · apply geo_inj a b k l _ hk
        rwa [RectanglePreparedGeometryTM2.geoLayout.slot.injective (Sum.inl_injective h)]⟩,
    fun k => by
      change Bool ≃ Alphabet (traceSlot a b k)
      unfold traceSlot
      split
      · rw [boolGeo]
      · exact Equiv.refl Bool⟩

private theorem trace_layout_none (a b : K) (k : Trace) (h : selectedGeo a b k=none) :
    traceSlot a b k=.inr (.inr k) := by simp [traceSlot,h]
private theorem trace_layout_some (a b : K) (k : Trace) (g : Geo) (h : selectedGeo a b k=some g) :
    traceSlot a b k=geoSlot g := by simp [traceSlot,h]

def tag : K → Fin 6
  | .outside => 0 | .left => 1 | .grid => 2 | .pin => 3 | .pad => 4 | .right => 5

theorem action_tag (x : Action) : RecipeTourTraceMachine.actionTag x=tag (RecipeActionCopyTM2.kind x) := by
  cases x <;> rfl

def machine (A : ℕ) : Phase → Stmt
  | .head (.small b) => .goto (fun _ => .small b)
  | .head (.large f a b) => .goto (fun _ => .copy f a b (.left f a b (.route a)))
  | .head q => relocate headLayout Phase.head (fun _ => .invalid) (RectanglePayoffHeadTM2.machine A q)
  | .copy f a b q => relocate copyLayout (Phase.copy f a b)
      (fun _ => .trace f a b (.route (tag a) (tag b))) (RecipePreparedActionCopiesTM2.machine q)
  | .trace f a b (.done d) => .goto (fun _ => .done f a b d)
  | .trace f a b q => relocate (traceLayout a b) (Phase.trace f a b) (fun _ => .invalid) (RecipeTourTraceTM2.machine q)
  | .small _ | .done _ _ _ _ | .invalid => .halt

def expand (s : RectanglePayoffHeadTM2.Stacks) : Stacks
  | .inl k => s k
  | .inr _ => []
def input (w m n rank q i j : ℕ) (v : Register) : Cfg :=
  let x := RectanglePayoffHeadTM2.input w m n rank q i j v
  ⟨x.l.map Phase.head,v,expand x.stk⟩
def copied (s : RectanglePayoffHeadTM2.Stacks) (g : Geo → List Bool)
    (x y : Action) : Stacks
  | .inl k => s k
  | .inr (.inl (.geometry _)) => []
  | .inr (.inl (.copies c b)) => RecipePreparedActionCopiesTM2.owned g x y (.copies c b)
  | .inr (.inr _) => []
abbrev scoreKey (c : Bool) (b : RecipeActionCopyTM2.Bank) : Bank := .inr (.inl (.copies c b))
def scoreFirst (s : Stacks) (c : Bool) : List Bool := s (scoreKey c .copyFirst)
def scoreSecond (s : Stacks) (c : Bool) : List Bool := s (scoreKey c .copySecond)

def trace_view (a b : K) (s : Stacks) : RecipeTourTraceTM2.Stacks := project (traceLayout a b) s
def records (a b : K) (r : RecipeTourTraceTM2.Result) (s : Stacks) :=
  RecipeTourTraceTM2.output r (trace_view a b s)

def price (A u : ℕ) := RectanglePayoffHeadTM2.price A u+RecipePreparedTypedGame.copyPrice u+RecipeTourTraceMachine.price u+25


private theorem head_code (A : ℕ) (q : RectanglePayoffHeadTM2.Phase)
    (h : ∃ p,q=.head p) :
    machine A (.head q)=relocate headLayout Phase.head (fun _ => .invalid) (RectanglePayoffHeadTM2.machine A q) := by
  obtain ⟨p,rfl⟩ := h
  rfl

private theorem head_proj (s : Stacks) (k : Head) : project headLayout s k=s (.inl k) := by
  change List.map id _=_
  exact List.map_id _

theorem lifted_head {A w m n rank q i j : ℕ} {v z : Register} {k : ℕ} {s : RectanglePayoffHeadTM2.Stacks}
    {p : RectanglePayoffHeadTM2.Phase}
    (H : Ticks (TM2.step (RectanglePayoffHeadTM2.machine A)) k
      (RectanglePayoffHeadTM2.input w m n rank q i j v) ⟨some p,z,s⟩) :
    Ticks (TM2.step (machine A)) k (input w m n rank q i j v) ⟨some (.head p),z,expand s⟩ := by
  have R : Related headLayout Phase.head (fun _ => .invalid) (RectanglePayoffHeadTM2.input w m n rank q i j v)
      (input w m n rank q i j v) := by
    refine ⟨rfl,rfl,?_⟩
    funext key;rw [head_proj];rfl
  obtain ⟨t,T,TP,TF⟩ := RectanglePayoffHeadTM2.lift_to_core A headLayout Phase.head
    (fun _ => .invalid) (machine A) (head_code A) H R
  have e : t=expand s := by
    funext b
    rcases b with (b|b)
    · have h := congrFun TP b
      rwa [head_proj] at h
    · exact TF _ (by intro r eq;cases eq)
  rwa [e] at T

private theorem geo_proj (s : RectanglePayoffHeadTM2.Stacks) (k : Geo) :
    project RectanglePreparedGeometryTM2.geoLayout s k=
      project copyLayout (expand s) (.geometry k) := by
  cases k with
  | raw b => cases b <;> rfl
  | numbered => rfl

private theorem copied_proj (s : RectanglePayoffHeadTM2.Stacks)
    (g : Geo → List Bool) (hg : project RectanglePreparedGeometryTM2.geoLayout s=g)
    (x y : Action) : project copyLayout (copied s g x y)=RecipePreparedActionCopiesTM2.owned g x y := by
  funext k
  cases k with
  | geometry b => exact (geo_proj s b).symm.trans (congrFun hg b)
  | copies c b =>
    change List.map id _=_
    exact List.map_id _

private theorem copy_start (s : RectanglePayoffHeadTM2.Stacks) (g : Geo → List Bool)
    (hg : project RectanglePreparedGeometryTM2.geoLayout s=g) :
    project copyLayout (expand s)=RecipePreparedActionCopiesTM2.owned g .outside .outside := by
  have he : expand s=copied s g .outside .outside := by
    funext k
    rcases k with (_|(k|_))
    · rfl
    · cases k with
      | geometry => rfl
      | copies c b => cases c <;> cases b <;> rfl
    · rfl
  rw [he,copied_proj _ _ hg]


theorem paid_copies {A w : ℕ} (f : Bool) (a b : K)
    (s : RectanglePayoffHeadTM2.Stacks) (x y : RawAction)
    (hx : RecipePreparedActionCopiesTM2.original f false a (project RectanglePreparedGeometryTM2.geoLayout s)=RecipeLabelMachine.encode w x)
    (hy : RecipePreparedActionCopiesTM2.original f true b (project RectanglePreparedGeometryTM2.geoLayout s)=RecipeLabelMachine.encode w y)
    (v : Register) :
    ∃ k≤RecipePreparedTypedGame.copyPrice w+2, ∃ z,
      Ticks (TM2.step (machine A)) k ⟨some (.head (.large f a b)),v,expand s⟩
        ⟨some (.trace f a b (.route (tag a) (tag b))),z,
          copied s (project RectanglePreparedGeometryTM2.geoLayout s) (RecipeLabelMachine.encode w x) (RecipeLabelMachine.encode w y)⟩ := by
  let g := project RectanglePreparedGeometryTM2.geoLayout s
  let X := RecipeLabelMachine.encode w x
  let Y := RecipeLabelMachine.encode w y
  have S : Ticks (TM2.step (machine A)) 1
      ⟨some (.head (.large f a b)),v,expand s⟩ ⟨some (.copy f a b (.left f a b (.route a))),v,expand s⟩ :=
    ticks_one rfl
  obtain ⟨k,hk,z,E,_,_⟩ := RecipePreparedActionCopiesTM2.encoded_pair w f a b g x y hx hy v
  have R : Related copyLayout (Phase.copy f a b) (fun _ => .trace f a b (.route (tag a) (tag b)))
      (RecipePreparedActionCopiesTM2.start f a b g v)
      (⟨some (.copy f a b (.left f a b (.route a))),v,expand s⟩ : Cfg) := ⟨rfl,rfl,copy_start s g rfl⟩
  obtain ⟨t,T,TP,TF⟩ := halt_to_next copyLayout (Phase.copy f a b)
    (fun _ => .trace f a b (.route (tag a) (tag b)))
    RecipePreparedActionCopiesTM2.machine (machine A) (fun _ => rfl) E R
  have hT : t=copied s g X Y := by
    apply StackActiveRelocate.frame_eq copyLayout t _
    · rw [TP,copied_proj _ _ rfl]
    · intro j J
      rw [TF j J]
      rcases j with (_|(j|_))
      · rfl
      · cases j with
        | geometry => rfl
        | copies c b => exact False.elim (J (.copies c b) rfl)
      · rfl
  rw [hT] at T
  exact ⟨1+k,by omega,z,ticks_join S T⟩


private theorem trace_init {w r : ℕ} (f : Bool) (a b : K) (s : RectanglePayoffHeadTM2.Stacks)
    (x y : RawAction)
    (hr : (project RectanglePreparedGeometryTM2.geoLayout s) (.raw .order)=bits w r)
    (hx : RecipePreparedActionCopiesTM2.original f false a (project RectanglePreparedGeometryTM2.geoLayout s)=RecipeLabelMachine.encode w x)
    (hy : RecipePreparedActionCopiesTM2.original f true b (project RectanglePreparedGeometryTM2.geoLayout s)=RecipeLabelMachine.encode w y)
    (z : Register) :
    Related (traceLayout a b) (Phase.trace f a b) (fun _ => .invalid)
      (RecipeTourTraceTM2.start (bits w r) (RecipeLabelMachine.encode w x) (RecipeLabelMachine.encode w y) z)
      (⟨some (.trace f a b (.route (tag a) (tag b))),z,
        copied s (project RectanglePreparedGeometryTM2.geoLayout s) (RecipeLabelMachine.encode w x) (RecipeLabelMachine.encode w y)⟩ : Cfg) := by
  have ha := (congrArg RecipeActionCopyTM2.kind hx.symm).trans
    (RecipePreparedActionCopiesTM2.original_kind f false a _)
  have hb := (congrArg RecipeActionCopyTM2.kind hy.symm).trans
    (RecipePreparedActionCopiesTM2.original_kind f true b _)
  refine ⟨?_,rfl,?_⟩
  · change some (Phase.trace f a b (.route (tag a) (tag b)))=some (Phase.trace f a b (.route _ _))
    rw [action_tag,action_tag,ha,hb]
  · funext k
    change trace_view a b (copied s (project RectanglePreparedGeometryTM2.geoLayout s)
      (RecipeLabelMachine.encode w x) (RecipeLabelMachine.encode w y)) k=
      RecipeTourTraceTM2.owned (bits w r) (RecipeLabelMachine.encode w x) (RecipeLabelMachine.encode w y) [] [] k
    cases k with
    | order =>
      have h := congrArg (fun e : RecipePreparedActionCopiesTM2.Stacks => e (.geometry (.raw .order)))
        (copied_proj s _ rfl (RecipeLabelMachine.encode w x) (RecipeLabelMachine.encode w y))
      exact h.trans hr
    | row | group =>
      rw [←hx]
      cases a <;> (change List.map id _=_;rw [List.map_id_fun]; first | rfl | (cases f <;> (change _=List.map id _;exact (List.map_id _).symm)))
    | rightRow | rightGroup =>
      rw [←hy]
      cases b <;> (change List.map id _=_;rw [List.map_id_fun]; first | rfl | (cases f <;> (change _=List.map id _;exact (List.map_id _).symm)))
    | _ => exact List.map_id _

private theorem trace_code (A : ℕ) (f : Bool) (a b : K) (p : RecipeTourTraceTM2.Phase)
    (v : Register) (s : Stacks)
    (h : (TM2.stepAux (RecipeTourTraceTM2.machine p) v (trace_view a b s)).l.isSome) :
    machine A (.trace f a b p)=relocate (traceLayout a b) (Phase.trace f a b) (fun _ => .invalid)
      (RecipeTourTraceTM2.machine p) := by cases p <;> first | rfl | cases h

theorem trace_owners_disjoint (a b : K) (k : Trace) :
    traceSlot a b k≠quantum ∧ traceSlot a b k≠template ∧ traceSlot a b k≠prepared ∧
    ∀ c f, traceSlot a b k≠scoreKey c f := by
  cases he : selectedGeo a b k with
  | none =>
    rw [trace_layout_none _ _ _ he]
    exact ⟨(by intro h;cases h),(by intro h;cases h),(by intro h;cases h),fun _ _ h => by cases h⟩
  | some g =>
    rw [trace_layout_some _ _ _ _ he]
    have hh : g≠.raw .q := by
      intro e;subst g
      unfold selectedGeo at he
      cases h : toPort k with
      | none => rw [h] at he;cases he
      | some c => rw [h] at he;cases c <;> cases a <;> cases b <;> cases he
    have T : geoSlot g≠template := by cases g with
      | raw k => cases k <;> decide
      | numbered => intro e;cases e
    have P : geoSlot g≠prepared := by cases g with
      | raw k => cases k <;> decide
      | numbered => intro e;cases e
    exact ⟨fun e => hh (RectanglePreparedGeometryTM2.geoLayout.slot.injective (Sum.inl_injective e)),
      T,P,fun _ _ e => by cases e⟩

theorem copied_then_trace {A w r : ℕ} (f : Bool) (a b : K)
    (s : RectanglePayoffHeadTM2.Stacks) (x y : RawAction)
    (hx : RecipePreparedActionCopiesTM2.original f false a (project RectanglePreparedGeometryTM2.geoLayout s)=RecipeLabelMachine.encode w x)
    (hy : RecipePreparedActionCopiesTM2.original f true b (project RectanglePreparedGeometryTM2.geoLayout s)=RecipeLabelMachine.encode w y)
    (hOrder : (project RectanglePreparedGeometryTM2.geoLayout s) (.raw .order)=bits w r)
    (hr : r<2^w) (hX : RecipeTourTraceMachine.fits r x) (hY : RecipeTourTraceMachine.fits r y)
    (hw : 3<2^w) (v : Register) :
    ∃ k≤RecipePreparedTypedGame.copyPrice w+RecipeTourTraceMachine.price w+25, ∃ z d t,
      Ticks (TM2.step (machine A)) k ⟨some (.head (.large f a b)),v,expand s⟩
        ⟨some (.done f a b d),z,t⟩ ∧
      records a b d t=RecipeTourTraceMachine.source w r x y ∧
      scoreFirst t false=RecipeActionCopyTM2.first (RecipeLabelMachine.encode w x) ∧
      scoreSecond t false=RecipeActionCopyTM2.second (RecipeLabelMachine.encode w x) ∧
      scoreFirst t true=RecipeActionCopyTM2.first (RecipeLabelMachine.encode w y) ∧
      scoreSecond t true=RecipeActionCopyTM2.second (RecipeLabelMachine.encode w y) ∧
      t quantum=expand s quantum ∧ t template=expand s template ∧ t prepared=expand s prepared := by
  obtain ⟨k,hk,z,K⟩ := paid_copies (A := A) f a b s x y hx hy v
  obtain ⟨l,hl,u,d,s',T,hT⟩ := RecipeTourTraceTM2.encoded_trace x y hr hX hY hw z
  obtain ⟨t,H,HP,HF⟩ := StackActiveRelocate.active_to_next (traceLayout a b) (Phase.trace f a b)
    (fun _ => .invalid) RecipeTourTraceTM2.machine (machine A) (trace_code A f a b) T
    (trace_init f a b s x y hOrder hx hy z)
  have H' : Ticks (TM2.step (machine A)) 1 ⟨some (.trace f a b (.done d)),u,t⟩
      ⟨some (.done f a b d),u,t⟩ := ticks_one rfl
  have Hkeep (c : Bool) (p : RecipeActionCopyTM2.Bank) := HF (scoreKey c p) (fun k h =>
    (trace_owners_disjoint a b k).2.2.2 c p h.symm)
  refine ⟨k+l+1,by omega,u,d,t,ticks_join (ticks_join K H) H',?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold records trace_view
    rwa [HP]
  · unfold scoreFirst;rw [Hkeep];rfl
  · unfold scoreSecond;rw [Hkeep];rfl
  · unfold scoreFirst;rw [Hkeep];rfl
  · unfold scoreSecond;rw [Hkeep];rfl
  · exact HF _ (fun k h => (trace_owners_disjoint a b k).1 h.symm)
  · exact HF _ (fun k h => (trace_owners_disjoint a b k).2.1 h.symm)
  · exact HF _ (fun k h => (trace_owners_disjoint a b k).2.2.1 h.symm)

def recordBankAt (a b : K) (d : RecipeTourTraceTM2.Result) (k : Fin 3) : Option (Bank × Bank) :=
  (RecipeTourTraceTM2.recordOwnerAt d k).map (fun p => (traceSlot a b p.1,traceSlot a b p.2))

theorem record_layout_injective (a b : K) : Function.Injective (traceSlot a b) :=
  (traceLayout a b).slot.injective


theorem stack_calls (A : ℕ) (p : Phase) : stackCalls (machine A p)≤max (A+1) 14 := by
  cases p with
  | head p =>
    cases p <;> first | (simp only [machine,relocate_calls]; exact RectanglePayoffHeadTM2.stack_calls A _) |
      exact Nat.zero_le _
  | copy f a b p =>
    rw [machine,relocate_calls]
    exact (RecipePreparedActionCopiesTM2.stack_calls p).trans (by omega)
  | trace f a b p =>
    cases p <;> first | (simp only [machine,relocate_calls]; exact (RecipeTourTraceTM2.stack_calls _).trans (by omega)) |
      exact Nat.zero_le _
  | _ => exact Nat.zero_le _

theorem encoded_small {A w m n rank q i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<2^w) (hj : j<2^w)
    (hs : (¬ i < min m n) ∨ (¬ j < min m n) ∨ (¬ (23≤min m n-rank+1))) (v : Register) :
    ∃ k≤price A w, ∃ z b s, Ticks (TM2.step (machine A)) k (input w m n rank q i j v)
      ⟨some (.small b),z,s⟩ ∧ s (.inl (RectanglePreparedGeometryTM2.outputBank b))=bits w (rectPayoff A m n rank q i j) := by
  obtain ⟨k,hk,z,b,s,E,EO⟩ := RectanglePayoffHeadTM2.encoded_small (A := A) hm hn hk hi hj hs v
  refine ⟨k+1,?_,z,b,expand s,ticks_join (lifted_head E) (ticks_one rfl),EO⟩
  unfold price
  omega

instance finitePhase : Finite Phase := by
  let f : Phase → RectanglePayoffHeadTM2.Phase ⊕ (Bool × K × K × RecipePreparedActionCopiesTM2.Phase) ⊕
    (Bool × K × K × RecipeTourTraceTM2.Phase) ⊕ Bool ⊕ (Bool × K × K × RecipeTourTraceTM2.Result) ⊕ Unit
    | .head q => .inl q
    | .copy b a c q => .inr (.inl (b,a,c,q))
    | .trace b a c q => .inr (.inr (.inl (b,a,c,q)))
    | .small b => .inr (.inr (.inr (.inl b)))
    | .done b a c r => .inr (.inr (.inr (.inr (.inl (b,a,c,r)))))
    | .invalid => .inr (.inr (.inr (.inr (.inr ()))))
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f])

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite _
noncomputable instance banking : Fintype Bank := inferInstanceAs (Fintype (Head ⊕ (Copy ⊕ Trace)))
noncomputable instance bankSymbols (k : Bank) : Fintype (Alphabet k) := by
  cases k with
  | inl k => exact RectanglePreparedGeometryTM2.bankSymbols k
  | inr => exact inferInstanceAs (Fintype Bool)

end Patience.Orders.Query.RectangleGeometryTraceTM2
