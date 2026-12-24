module
public import Patience.OrdersRecipeTourTraceMachine
public import Patience.OrdersRecipeTourMainReadTM2

/-! # Actual raw trace generation with at most three physical read records.
Routing uses only finite action tags, not numeric values encoded in words.
Both preserving copies are paid exactly when the source needs two children. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourTraceTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Register := Option Bool
inductive Tail | single | repeatFirst | main deriving DecidableEq, Repr, Fintype
inductive Result | empty | single (a : Bool) | repeatFirst (a b : Bool) | main (a : Bool) (r : RecipeTourMainReadTM2.Result)
deriving DecidableEq, Repr, Fintype
inductive Bank | order | row | group | rightRow | rightGroup | rowCopy | groupCopy
  | copy (group : Bool) (b : SpanWordTransformTM2.Bank)
  | first (second : Bool) (b : RecipeTourFirstReadTM2.Bank)
  | main (b : RecipeTourMainReadTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool
inductive Phase | route (x y : Fin 6) | copy (t : Tail) (group : Bool) (p : SpanWordTransformTM2.Phase)
  | first (t : Tail) (p : RecipeTourFirstReadTM2.Phase)
  | repeatFirst (b : Bool) (p : RecipeTourFirstReadTM2.Phase)
  | main (a : Bool) (p : RecipeTourMainReadTM2.Phase)
  | done (r : Result) | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def copySlot (g : Bool) : SpanWordTransformTM2.Bank → Bank
  | .src => if g then .group else .row
  | .out => if g then .groupCopy else .rowCopy
  | b => .copy g b
def firstSlot (t : Tail) : RecipeTourFirstReadTM2.Bank → Bank
  | .row => if t=.single then .row else .rowCopy
  | .group => if t=.single then .group else .groupCopy
  | b => .first false b
def repeatSlot : RecipeTourFirstReadTM2.Bank → Bank
  | .row => .row | .group => .group | b => .first true b
def mainSlot : RecipeTourMainReadTM2.Bank → Bank
  | .prep .order => .order | .prep .rowU => .row | .prep .groupG => .group
  | .prep .rowV => .rightRow | .prep .groupH => .rightGroup | b => .main b

def copyLayout (g : Bool) : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨copySlot g,by intro a b h;cases g <;> cases a <;> cases b <;> simp_all [copySlot]⟩,fun _ => Equiv.refl Bool⟩
def firstLayout (t : Tail) : Layout RecipeTourFirstReadTM2.Alphabet Alphabet :=
  ⟨⟨firstSlot t,by intro a b h;cases t <;> cases a <;> cases b <;> simp_all [firstSlot]⟩,fun _ => Equiv.refl Bool⟩
def repeatLayout : Layout RecipeTourFirstReadTM2.Alphabet Alphabet :=
  ⟨⟨repeatSlot,by intro a b h;cases a <;> cases b <;> simp_all [repeatSlot]⟩,fun _ => Equiv.refl Bool⟩
def mainLayout : Layout RecipeTourMainReadTM2.Alphabet Alphabet :=
  ⟨⟨mainSlot,by intro a b h;cases a <;> cases b <;> (try cases_type RecipeTourMainPrepTM2.Bank) <;> (try cases_type RecipeTourMainPrepTM2.Bank) <;> simp_all [mainSlot]⟩,fun _ => Equiv.refl Bool⟩

def nextRoute (x y : Fin 6) : Phase :=
  if x=2 then
    if y=2 then .copy .main false (.take (.mask true))
    else if y=5 then .copy .repeatFirst false (.take (.mask true))
    else .first .single (.copy (.take (.mask true)))
  else .done .empty
def nextCopy (t : Tail) (g : Bool) : Phase :=
  if g then .first t (.copy (.take (.mask true))) else .copy t true (.take (.mask true))
def nextFirst (t : Tail) (b : Bool) : Phase :=
  match t with
  | .single => .done (.single b)
  | .repeatFirst => .repeatFirst b (.copy (.take (.mask true)))
  | .main => .main b (.prep (.eq (.forward (.packet (.left,false)))))
def machine : Phase → Stmt
  | .route x y => .goto (fun _ => nextRoute x y)
  | .copy t g p => relocate (copyLayout g) (Phase.copy t g) (fun _ => nextCopy t g) (SpanWordTransformTM2.machine p)
  | .first t (.done b) => .goto (fun _ => nextFirst t b)
  | .first t p => relocate (firstLayout t) (Phase.first t) (fun _ => .invalid) (RecipeTourFirstReadTM2.machine p)
  | .repeatFirst a (.done b) => .goto (fun _ => .done (.repeatFirst a b))
  | .repeatFirst a p => relocate repeatLayout (Phase.repeatFirst a) (fun _ => .invalid) (RecipeTourFirstReadTM2.machine p)
  | .main a (.done r) => .goto (fun _ => .done (.main a r))
  | .main a p => relocate mainLayout (Phase.main a) (fun _ => .invalid) (RecipeTourMainReadTM2.machine p)
  | .done _ | .invalid => .halt

def fields : RecipeLabelMachine.Encoded → List Bool × List Bool
  | .grid x g => (x,g) | .pin g => (g,[]) | .pad i => (i,[]) | _ => ([],[])
def owned (r : List Bool) (x y : RecipeLabelMachine.Encoded) (u g : List Bool) : Stacks
  | .order => r | .row => (fields x).1 | .group => (fields x).2
  | .rightRow => (fields y).1 | .rightGroup => (fields y).2
  | .rowCopy => u | .groupCopy => g | _ => []
def start (r : List Bool) (x y : RecipeLabelMachine.Encoded) (v : Register) : Cfg :=
  ⟨some (.route (RecipeTourTraceMachine.actionTag x) (RecipeTourTraceMachine.actionTag y)),v,owned r x y [] []⟩
def firstRecord (t : Tail) (b : Bool) (s : Stacks) : RecipeTourFirstReadMachine.Read :=
  ⟨s (firstSlot t .row),s (firstSlot t (RecipeTourFirstReadTM2.colBank b))⟩
def repeatRecord (b : Bool) (s : Stacks) : RecipeTourFirstReadMachine.Read :=
  ⟨s (repeatSlot .row),s (repeatSlot (RecipeTourFirstReadTM2.colBank b))⟩
def output (r : Result) (s : Stacks) : List RecipeTourFirstReadMachine.Read :=
  match r with
  | .empty => []
  | .single a => [firstRecord .single a s]
  | .repeatFirst a b => [firstRecord .repeatFirst a s,repeatRecord b s]
  | .main a b => firstRecord .main a s::RecipeTourMainReadTM2.output b (project mainLayout s)

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | copy t g p => rw [machine,relocate_calls];exact SpanWordTransformTM2.stack_calls p
  | first t p =>
    cases p
    all_goals first | exact Nat.zero_le _ | (change stackCalls (relocate (firstLayout t) (Phase.first t) (fun _ => .invalid) (RecipeTourFirstReadTM2.machine _))≤1;rw [relocate_calls];exact RecipeTourFirstReadTM2.stack_calls _)
  | repeatFirst a p =>
    cases p
    all_goals first | exact Nat.zero_le _ | (change stackCalls (relocate repeatLayout (Phase.repeatFirst a) (fun _ => .invalid) (RecipeTourFirstReadTM2.machine _))≤1;rw [relocate_calls];exact RecipeTourFirstReadTM2.stack_calls _)
  | main a p =>
    cases p
    all_goals first | exact Nat.zero_le _ | (change stackCalls (relocate mainLayout (Phase.main a) (fun _ => .invalid) (RecipeTourMainReadTM2.machine _))≤1;rw [relocate_calls];exact RecipeTourMainReadTM2.stack_calls _)
  | _ => exact Nat.zero_le _

private theorem view {K : Type} (e : Layout (fun _ : K => Bool) Alphabet)
    (he : ∀ k,e.symbols k=Equiv.refl Bool) (s : Stacks) (k : K) :
    project e s k=s (e.slot k) := by simp [project,he]

private theorem framing {K : Type} (e : Layout (fun _ : K => Bool) Alphabet)
    (he : ∀ k,e.symbols k=Equiv.refl Bool) {s t : Stacks} {d : K → List Bool}
    (hp : project e s=d) (hv : ∀ k,d k=t (e.slot k))
    (hf : ∀ j,(∀ k,j≠e.slot k)→s j=t j) : s=t := by
  funext j
  by_cases h : ∃ k,j=e.slot k
  · obtain ⟨k,rfl⟩ := h
    have h' := congrFun hp k
    rw [view e he] at h'
    exact h'.trans (hv k)
  · exact hf j (fun k e => h ⟨k,e⟩)

private theorem active_start {K L : Type} [DecidableEq K]
    (child : L → TM2.Stmt (fun _ : K => Bool) L Register)
    {n : ℕ} {a z : TM2.Cfg (fun _ : K => Bool) L Register}
    (h : Ticks (TM2.step child) n a z) (hz : z.l≠none) : a.l≠none := by
  cases h with
  | nil => exact hz
  | cons h _ => intro e; rcases a with ⟨p,v,s⟩; change p=none at e; subst p; cases h

private theorem link_active {K L : Type} [DecidableEq K] (e : Layout (fun _ : K => Bool) Alphabet)
    (tag : L → Phase) (finish : Register → Phase)
    (child : L → TM2.Stmt (fun _ : K => Bool) L Register)
    (hcode : ∀ p v s, (TM2.stepAux (child p) v s).l≠none → machine (tag p)=relocate e tag finish (child p))
    {n : ℕ} {a z : TM2.Cfg (fun _ : K => Bool) L Register}
    (h : Ticks (TM2.step child) n a z) (hz : z.l≠none)
    {b : Cfg} (hb : Related e tag finish a b) :
    ∃ d, Ticks (TM2.step machine) n b d ∧ Related e tag finish z d ∧
      (∀ j, (∀ k, j≠e.slot k) → d.stk j=b.stk j) := by
  induction h generalizing b with
  | nil _ => exact ⟨b,.nil b,hb,fun _ _ => rfl⟩
  | @cons n a u z h hu ih =>
    rcases a with ⟨p,v,r⟩
    cases p with
    | none => cases h
    | some q =>
      rcases b with ⟨p',v',s⟩
      obtain ⟨hq,hv,hs⟩ := hb
      change p'=some (tag q) at hq
      change v'=v at hv
      change project e s=r at hs
      subst p'
      subst v'
      subst r
      have hnot : (TM2.stepAux (child q) v (project e s)).l≠none := by
        have h' : TM2.stepAux (child q) v (project e s)=u := Option.some.inj h
        rw [h'];exact active_start child hu hz
      let mid := TM2.stepAux (relocate e tag finish (child q)) v s
      have hM : TM2.step machine ⟨some (tag q),v,s⟩=some mid := by
        rw [TM2.step,hcode q v (project e s) hnot]
      have hh := relocate_step e tag finish (child q) s v
      have hx : TM2.stepAux (child q) v (project e s)=u := Option.some.inj h
      rw [hx] at hh
      obtain ⟨d,hD,hr,hf'⟩ := ih hz hh
      exact ⟨d,.cons hM hD,hr,fun j hj => (hf' j hj).trans (relocate_frame e tag finish (child q) s v j hj)⟩


private theorem copy_run (t : Tail) (b : Bool) (s : Stacks) (w : ℕ)
    (hw : (s (copySlot b .src)).length=w)
    (he : s (copySlot b .out)=[]) (hs : ∀ k,s (.copy b k)=[]) (v : Register) :
    ∃ k≤7*w+4, ∃ z,
      Ticks (TM2.step machine) k ⟨some (.copy t b (.take (.mask true))),v,s⟩
        ⟨some (nextCopy t b),z,Function.update s (copySlot b .out) (s (copySlot b .src))⟩ := by
  obtain ⟨k,hk,z,e⟩ := SpanWordTransformTM2.encoded_transform (.mask true) (s (copySlot b .src)) v
  rw [SpanWordTransformMachine.word_mask_true] at e
  obtain ⟨u,f,hp,hf⟩ := halt_to_next (copyLayout b) (Phase.copy t b) (fun _ => nextCopy t b)
    SpanWordTransformTM2.machine machine (fun _ => rfl) e
    (b := ⟨some (.copy t b (.take (.mask true))),v,s⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext j;rw [view _ (fun _ => rfl)];cases j <;> first | rfl | exact he | exact hs _)
  have eu : u=Function.update s (copySlot b .out) (s (copySlot b .src)) := by
    apply framing (copyLayout b) (fun _ => rfl) hp
    · intro j;cases b <;> cases j <;> simp [copyLayout,copySlot,Function.update,SpanWordTransformTM2.bank] <;> exact hs _
    · intro j hj;rw [hf j hj]
      have hne : j≠copySlot b .out := hj .out
      simp [Function.update,hne]
  rw [eu] at f
  simp [hw,SpanWordTransformMachine.price] at hk
  exact ⟨k,hk,z,f⟩

private theorem paired_copies (t : Tail) (r u g : List Bool) (y : RecipeLabelMachine.Encoded)
    (w : ℕ) (hu : u.length=w) (hg : g.length=w) (z : Register) :
    ∃ k≤14*w+8, ∃ z',
      Ticks (TM2.step machine) k ⟨some (.copy t false (.take (.mask true))),z,owned r (.grid u g) y [] []⟩
        ⟨some (.first t (.copy (.take (.mask true)))),z',owned r (.grid u g) y u g⟩ := by
  obtain ⟨k,hk,z₁,e⟩ := copy_run t false (owned r (.grid u g) y [] []) w hu rfl (fun _ => rfl) z
  have e₁ : Function.update (owned r (.grid u g) y [] []) .rowCopy u=owned r (.grid u g) y u [] := by
    funext j;cases j <;> simp [Function.update,owned]
  change Ticks (TM2.step machine) k _ ⟨some (nextCopy t false),z₁,Function.update (owned r (.grid u g) y [] []) .rowCopy u⟩ at e
  rw [e₁] at e
  obtain ⟨l,hl,z₂,f⟩ := copy_run t true (owned r (.grid u g) y u []) w hg rfl (fun _ => rfl) z₁
  have e₂ : Function.update (owned r (.grid u g) y u []) .groupCopy g=owned r (.grid u g) y u g := by
    funext j;cases j <;> simp [Function.update,owned]
  change Ticks (TM2.step machine) l _ ⟨some (nextCopy t true),z₂,Function.update (owned r (.grid u g) y u []) .groupCopy g⟩ at f
  rw [e₂] at f
  exact ⟨k+l,by omega,z₂,ticks_join e f⟩

private theorem first_run {w u g : ℕ} (hg : g<2^w) (hw : 3<2^w)
    (t : Tail) (r : List Bool) (y : RecipeLabelMachine.Encoded) (z : Register) :
    let U := bits w u
    let G := bits w g
    let S := owned r (.grid U G) y (if t=.single then [] else U) (if t=.single then [] else G)
    ∃ k≤RecipeTourFirstReadMachine.price w+6, ∃ v b s,
      Ticks (TM2.step machine) k ⟨some (.first t (.copy (.take (.mask true)))),z,S⟩
        ⟨some (nextFirst t b),v,s⟩ ∧
      firstRecord t b s=RecipeTourFirstReadMachine.encode w (u,(columnRun w g (firstRun w g).1).1) ∧
      (∀ j,(∀ k,j≠firstSlot t k) → s j=S j) := by
  intro U G S
  obtain ⟨k,hk,b,s,e,hu,hc⟩ := RecipeTourFirstReadTM2.encoded_firstRead (u:=u) hg hw z
  obtain ⟨⟨p,v,s'⟩,f,hp,hf⟩ := link_active (firstLayout t) (Phase.first t) (fun _ => .invalid)
    RecipeTourFirstReadTM2.machine (by intro p v s hp;cases p <;> first | rfl | exact False.elim (hp rfl))
    e (by simp) (b := ⟨some (.first t (.copy (.take (.mask true)))),z,S⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext j;rw [view _ (fun _ => rfl)]
      cases j <;> cases t <;> first | rfl | (rename_i k;cases k <;> rfl))
  obtain ⟨hp1,hpv,hps⟩ := hp
  change p=some (.first t (.done b)) at hp1
  subst p
  have step' : TM2.step machine ⟨some (.first t (.done b)),v,s'⟩ = some ⟨some (nextFirst t b),v,s'⟩ := rfl
  have hu' := congrFun hps RecipeTourFirstReadTM2.Bank.row
  rw [view _ (fun _ => rfl)] at hu'
  have hc' := congrFun hps (RecipeTourFirstReadTM2.colBank b)
  rw [view _ (fun _ => rfl)] at hc'
  refine ⟨k+1,by omega,v,b,s',ticks_join f (ticks_one step'),?_,hf⟩
  exact congrArg₂ RecipeTourFirstReadMachine.Read.mk (hu'.trans hu) (hc'.trans hc)


private theorem repeat_ne (a b : RecipeTourFirstReadTM2.Bank) :
    repeatSlot a≠firstSlot .repeatFirst b := by cases a <;> cases b <;> simp [repeatSlot,firstSlot]

private theorem main_ne (a : RecipeTourMainReadTM2.Bank) (b : RecipeTourFirstReadTM2.Bank) :
    mainSlot a≠firstSlot .main b := by
  cases a <;> cases b <;> (try cases_type RecipeTourMainPrepTM2.Bank) <;> simp [mainSlot,firstSlot]

private theorem first_frame {s t : Stacks} (tail : Tail) (b : Bool)
    (h : ∀ k,t (firstSlot tail k)=s (firstSlot tail k)) :
    firstRecord tail b t=firstRecord tail b s :=
  congrArg₂ RecipeTourFirstReadMachine.Read.mk (h .row) (h (RecipeTourFirstReadTM2.colBank b))

private theorem encoded_single {w r u g : ℕ} (y : RawAction) (hy : RecipeTourTraceMachine.singleTail y)
    (hg : g<2^w) (hw : 3<2^w) (z : Register) :
    ∃ k≤RecipeTourTraceMachine.price w+22, ∃ v b s,
      Ticks (TM2.step machine) k (start (bits w r) (RecipeLabelMachine.encode w (.grid u g)) (RecipeLabelMachine.encode w y) z)
        ⟨some (.done b),v,s⟩ ∧ output b s=RecipeTourTraceMachine.source w r (.grid u g) y := by
  let Y := RecipeLabelMachine.encode w y
  have e : TM2.step machine (start (bits w r) (RecipeLabelMachine.encode w (.grid u g)) Y z)=
      some ⟨some (.first .single (.copy (.take (.mask true)))),z,owned (bits w r) (.grid (bits w u) (bits w g)) Y [] []⟩ := by
    cases y <;> first | rfl | exact False.elim hy
  obtain ⟨k,hk,v,b,s,f,ho,hf⟩ := first_run (u:=u) hg hw .single (bits w r) Y z
  refine ⟨1+k,by unfold RecipeTourTraceMachine.price RecipeTourFirstReadMachine.price at *;omega,v,.single b,s,ticks_join (ticks_one e) f,?_⟩
  cases y <;> first | exact False.elim hy | simp [output,ho,RecipeTourTraceMachine.source,rawTraceRun,firstReadRun]

private theorem encoded_repeat {w r u g : ℕ} (hg : g<2^w) (hw : 3<2^w) (z : Register) :
    ∃ k≤RecipeTourTraceMachine.price w+22, ∃ v b s,
      Ticks (TM2.step machine) k (start (bits w r) (RecipeLabelMachine.encode w (.grid u g)) .right z)
        ⟨some (.done b),v,s⟩ ∧ output b s=RecipeTourTraceMachine.source w r (.grid u g) .right := by
  let R := bits w r
  let U := bits w u
  let G := bits w g
  have e : TM2.step machine (start R (.grid U G) .right z)=
      some ⟨some (.copy .repeatFirst false (.take (.mask true))),z,owned R (.grid U G) .right [] []⟩ := rfl
  obtain ⟨k,hk,v,f⟩ := paired_copies .repeatFirst R U G .right w (bits_length ..) (bits_length ..) z
  obtain ⟨l,hl,v₁,a,s,g₁,hfirst,hf⟩ := first_run (u:=u) hg hw .repeatFirst R .right v
  have base := ticks_join (ticks_join (ticks_one e) f) g₁
  obtain ⟨m,hm,b,t,g₂,hrow,hcol⟩ := RecipeTourFirstReadTM2.encoded_firstRead (u:=u) hg hw v₁
  obtain ⟨⟨p,v₂,t'⟩,f',hp,hf'⟩ := link_active repeatLayout (Phase.repeatFirst a) (fun _ => .invalid)
    RecipeTourFirstReadTM2.machine (by intro p v s hp;cases p <;> first | rfl | exact False.elim (hp rfl))
    g₂ (by simp) (b := ⟨some (.repeatFirst a (.copy (.take (.mask true)))),v₁,s⟩) (by
      refine ⟨rfl,rfl,?_⟩
      funext j
      rw [view _ (fun _ => rfl)]
      change s (repeatSlot j)=_
      rw [hf _ (repeat_ne j)]
      cases j <;> first | rfl | (rename_i k;cases k <;> rfl))
  obtain ⟨hp1,hpv,hps⟩ := hp
  change p=some (.repeatFirst a (.done b)) at hp1
  subst p
  have step' : TM2.step machine ⟨some (.repeatFirst a (.done b)),v₂,t'⟩=
      some ⟨some (.done (.repeatFirst a b)),v₂,t'⟩ := rfl
  have hfirst' : firstRecord .repeatFirst a t'=firstRecord .repeatFirst a s :=
    first_frame _ _ (fun k => hf' _ (fun j h => repeat_ne j k h.symm))
  have hrow' := congrFun hps RecipeTourFirstReadTM2.Bank.row
  rw [view _ (fun _ => rfl)] at hrow'
  have hcol' := congrFun hps (RecipeTourFirstReadTM2.colBank b)
  rw [view _ (fun _ => rfl)] at hcol'
  have hrep : repeatRecord b t'=RecipeTourFirstReadMachine.encode w (u,(columnRun w g (firstRun w g).1).1) :=
    congrArg₂ RecipeTourFirstReadMachine.Read.mk (hrow'.trans hrow) (hcol'.trans hcol)
  refine ⟨1+k+l+m+1,by unfold RecipeTourTraceMachine.price RecipeTourFirstReadMachine.price at *;omega,v₂,.repeatFirst a b,t',
    ticks_join (ticks_join base f') (ticks_one step'),?_⟩
  simp [output,hfirst',hfirst,hrep,RecipeTourTraceMachine.source,rawTraceRun,firstReadRun]

private theorem encoded_full {w r u g v h : ℕ} (hr : r<2^w) (hg : g<r) (hh : h<r) (hw : 3<2^w) (z : Register) :
    ∃ k≤RecipeTourTraceMachine.price w+22, ∃ v' b s,
      Ticks (TM2.step machine) k (start (bits w r) (RecipeLabelMachine.encode w (.grid u g)) (RecipeLabelMachine.encode w (.grid v h)) z)
        ⟨some (.done b),v',s⟩ ∧ output b s=RecipeTourTraceMachine.source w r (.grid u g) (.grid v h) := by
  let R := bits w r
  let U := bits w u
  let G := bits w g
  let V := bits w v
  let H := bits w h
  let Y := RecipeLabelMachine.Encoded.grid V H
  have e : TM2.step machine (start R (.grid U G) Y z)=
      some ⟨some (.copy .main false (.take (.mask true))),z,owned R (.grid U G) Y [] []⟩ := rfl
  obtain ⟨k,hk,z₁,f⟩ := paired_copies .main R U G Y w (bits_length ..) (bits_length ..) z
  obtain ⟨l,hl,z₂,a,s,g₁,hfirst,hf⟩ := first_run (u:=u) (hg.trans hr) hw .main R Y z₁
  have base := ticks_join (ticks_join (ticks_one e) f) g₁
  obtain ⟨m,hm,z₃,b,t,g₂,hmain⟩ := RecipeTourMainReadTM2.encoded_mainRead (u:=u) (v:=v) hr hg hh z₂
  obtain ⟨⟨p,z₄,t'⟩,f',hp,hf'⟩ := link_active mainLayout (Phase.main a) (fun _ => .invalid)
    RecipeTourMainReadTM2.machine (by intro p v s hp;cases p <;> first | rfl | exact False.elim (hp rfl))
    g₂ (by simp) (b := ⟨some (.main a (.prep (.eq (.forward (.packet (.left,false)))))),z₂,s⟩) (by
      refine ⟨rfl,rfl,?_⟩
      funext j
      rw [view _ (fun _ => rfl)]
      change s (mainSlot j)=_
      rw [hf _ (main_ne j)]
      cases j <;> first | rfl | (rename_i k;cases k <;> first | rfl | (rename_i j;cases j <;> rfl)))
  obtain ⟨hp1,hpv,hps⟩ := hp
  change p=some (.main a (.done b)) at hp1
  subst p
  have step' : TM2.step machine ⟨some (.main a (.done b)),z₄,t'⟩=
      some ⟨some (.done (.main a b)),z₄,t'⟩ := rfl
  have hfirst' : firstRecord .main a t'=firstRecord .main a s :=
    first_frame _ _ (fun k => hf' _ (fun j h => main_ne j k h.symm))
  refine ⟨1+k+l+m+1,by unfold RecipeTourTraceMachine.price RecipeTourMainReadMachine.price RecipeTourFirstReadMachine.price at *;omega,z₄,.main a b,t',
    ticks_join (ticks_join base f') (ticks_one step'),?_⟩
  change firstRecord .main a t'::RecipeTourMainReadTM2.output b (project mainLayout t')=_
  rw [hfirst',hfirst,hps,hmain]
  simp [RecipeTourTraceMachine.source,rawTraceRun,firstReadRun]

theorem encoded_trace {w r : ℕ} (x y : RawAction) (hr : r<2^w) (hx : RecipeTourTraceMachine.fits r x)
    (hy : RecipeTourTraceMachine.fits r y) (hw : 3<2^w) (z : Register) :
    ∃ k≤RecipeTourTraceMachine.price w+22, ∃ v b s,
      Ticks (TM2.step machine) k (start (bits w r) (RecipeLabelMachine.encode w x) (RecipeLabelMachine.encode w y) z)
        ⟨some (.done b),v,s⟩ ∧ output b s=RecipeTourTraceMachine.source w r x y := by
  cases x
  case grid u g =>
    change g<r at hx
    cases y
    case grid v h => exact encoded_full hr hx hy hw z
    case right => exact encoded_repeat (hx.trans hr) hw z
    all_goals exact encoded_single _ (by trivial) (hx.trans hr) hw z
  all_goals
    refine ⟨1,by unfold RecipeTourTraceMachine.price;omega,z,.empty,_,ticks_one rfl,?_⟩
    cases y <;> rfl

noncomputable section
local instance : Fintype SpanWordTransformTM2.Phase := Fintype.ofFinite _
deriving instance Fintype for Phase
end
end Patience.Orders.Query.RecipeTourTraceTM2
