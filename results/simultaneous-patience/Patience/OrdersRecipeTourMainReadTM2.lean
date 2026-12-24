module
public import Patience.OrdersRecipeTourMainPrepTM2

/-! # The literal mainReadRun with actual successor and two column calls.
Terminal finite record descriptors reference the physical row/column owners.
The empty branches produce no record and perform no column arithmetic. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourMainReadTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Register := Option Bool
abbrev Target := RecipeTourSuccessorTM2.Result
inductive Result | empty | pair (target : Target) (left right : Bool)
deriving DecidableEq, Repr, Fintype
inductive Bank | prep (b : RecipeTourMainPrepTM2.Bank) | succ (b : RecipeTourSuccessorTM2.Bank)
  | column (right : Bool) (b : RecipeTourColumnTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool
inductive Phase | prep (p : RecipeTourMainPrepTM2.Phase) | succ (p : RecipeTourSuccessorTM2.Phase)
  | left (c : Target) (p : RecipeTourColumnTM2.Phase)
  | right (c : Target) (b : Bool) (p : RecipeTourColumnTM2.Phase)
  | done (r : Result) | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def succSlot : RecipeTourSuccessorTM2.Bank → Bank
  | .order => .prep .order
  | .choice .leftInput => .prep .h2
  | .choice .rightInput => .prep .g3
  | b => .succ b
def candidate (c : Target) : Bank := succSlot ((RecipeTourSuccessorTM2.outputBank c).getD .order)
def leftSlot (c : Target) : RecipeTourColumnTM2.Bank → Bank
  | .group => .prep .groupG | .candidate => candidate c | b => .column false b
def rightSlot : RecipeTourColumnTM2.Bank → Bank
  | .group => .prep .groupH | .candidate => .prep .g2 | b => .column true b
def prepLayout : Layout RecipeTourMainPrepTM2.Alphabet Alphabet :=
  ⟨⟨Bank.prep,fun _ _ h => Bank.prep.inj h⟩,fun _ => Equiv.refl Bool⟩
def succLayout : Layout RecipeTourSuccessorTM2.Alphabet Alphabet :=
  ⟨⟨succSlot,by intro a b h;cases a <;> cases b <;> (try cases_type RecipeTourChoiceTM2.Bank) <;> (try cases_type RecipeTourChoiceTM2.Bank) <;> simp_all [succSlot]⟩,fun _ => Equiv.refl Bool⟩
def leftLayout (c : Target) : Layout RecipeTourColumnTM2.Alphabet Alphabet :=
  ⟨⟨leftSlot c,by intro a b h;cases a <;> cases b <;> cases c <;> (try cases_type Bool) <;> (try cases_type Bool) <;> simp_all [leftSlot,candidate,succSlot,RecipeTourSuccessorTM2.outputBank,RecipeTourWrapTM2.outputBank,RecipeTourSuccessorTM2.wrapSlot]⟩,fun _ => Equiv.refl Bool⟩
def rightLayout : Layout RecipeTourColumnTM2.Alphabet Alphabet :=
  ⟨⟨rightSlot,by intro a b h;cases a <;> cases b <;> simp_all [rightSlot]⟩,fun _ => Equiv.refl Bool⟩
def nextSucc : Target → Phase
  | .absent => .done .empty
  | c => .left c (.compare (.packet (.left,false)))
def nextLeft (c : Target) : Register → Phase
  | some b => .right c b (.compare (.packet (.left,false))) | none => .invalid
def nextRight (c : Target) (b : Bool) : Register → Phase
  | some d => .done (.pair c b d) | none => .invalid
def machine : Phase → Stmt
  | .prep .equal => .goto (fun _ => .done .empty)
  | .prep .ready => .goto (fun _ => .succ (.choose (.literal (.take (.literal 0)))))
  | .prep p => relocate prepLayout Phase.prep (fun _ => .invalid) (RecipeTourMainPrepTM2.machine p)
  | .succ (.done c) => .goto (fun _ => nextSucc c)
  | .succ p => relocate succLayout Phase.succ (fun _ => .invalid) (RecipeTourSuccessorTM2.machine p)
  | .left c p => relocate (leftLayout c) (Phase.left c) (nextLeft c) (RecipeTourColumnTM2.machine p)
  | .right c b p => relocate rightLayout (Phase.right c b) (nextRight c b) (RecipeTourColumnTM2.machine p)
  | .done _ | .invalid => .halt
def owned (s : RecipeTourMainPrepTM2.Stacks) : Stacks
  | .prep b => s b | _ => []
def start (r u g v h : List Bool) (z : Register) : Cfg :=
  ⟨some (.prep (.eq (.forward (.packet (.left,false))))),z,owned (RecipeTourMainPrepTM2.owned r u v g h [] [] [] [] [])⟩
def output (r : Result) (s : Stacks) : List RecipeTourFirstReadMachine.Read :=
  match r with
  | .empty => []
  | .pair c a b =>
    [⟨s (.prep .rowU),s (leftSlot c (RecipeTourColumnTM2.outputBank a))⟩,
      ⟨s (.prep .rowV),s (rightSlot (RecipeTourColumnTM2.outputBank b))⟩]

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | prep p =>
    cases p with
    | eq p => change stackCalls (relocate prepLayout Phase.prep (fun _ => .invalid) (RecipeTourMainPrepTM2.machine (.eq p)))≤1;rw [relocate_calls];exact RecipeTourMainPrepTM2.stack_calls _
    | copy n p => change stackCalls (relocate prepLayout Phase.prep (fun _ => .invalid) (RecipeTourMainPrepTM2.machine (.copy n p)))≤1;rw [relocate_calls];exact RecipeTourMainPrepTM2.stack_calls _
    | _ => exact Nat.zero_le _
  | succ p =>
    cases p with
    | done _ | invalid => exact Nat.zero_le _
    | choose p => change stackCalls (relocate succLayout Phase.succ (fun _ => .invalid) (RecipeTourSuccessorTM2.machine (.choose p)))≤1;rw [relocate_calls];exact RecipeTourSuccessorTM2.stack_calls _
    | wrap b p => change stackCalls (relocate succLayout Phase.succ (fun _ => .invalid) (RecipeTourSuccessorTM2.machine (.wrap b p)))≤1;rw [relocate_calls];exact RecipeTourSuccessorTM2.stack_calls _
    | inc p => change stackCalls (relocate succLayout Phase.succ (fun _ => .invalid) (RecipeTourSuccessorTM2.machine (.inc p)))≤1;rw [relocate_calls];exact RecipeTourSuccessorTM2.stack_calls _
    | eq p => change stackCalls (relocate succLayout Phase.succ (fun _ => .invalid) (RecipeTourSuccessorTM2.machine (.eq p)))≤1;rw [relocate_calls];exact RecipeTourSuccessorTM2.stack_calls _
  | left c p => rw [machine,relocate_calls];exact RecipeTourColumnTM2.stack_calls p
  | right c b p => rw [machine,relocate_calls];exact RecipeTourColumnTM2.stack_calls p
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
    (hcode : ∀ p, child p≠.halt → machine (tag p)=relocate e tag finish (child p))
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
      have hnot : child q≠.halt := by
        intro he
        have hu' : u.l=none := by
          have h' := Option.some.inj h
          change TM2.stepAux (child q) v (project e s)=u at h'
          rw [he] at h'
          rw [←h']; rfl
        exact active_start child hu hz hu'
      let mid := TM2.stepAux (relocate e tag finish (child q)) v s
      have hM : TM2.step machine ⟨some (tag q),v,s⟩=some mid := by
        rw [TM2.step,hcode q hnot]
      have hh := relocate_step e tag finish (child q) s v
      have hx : TM2.stepAux (child q) v (project e s)=u := Option.some.inj h
      rw [hx] at hh
      obtain ⟨d,hD,hr,hf'⟩ := ih hz hh
      exact ⟨d,.cons hM hD,hr,fun j hj => (hf' j hj).trans (relocate_frame e tag finish (child q) s v j hj)⟩

private theorem right_left_ne (c : Target) (a j : RecipeTourColumnTM2.Bank) :
    rightSlot j≠leftSlot c a := by
  cases c with
  | wrapped x y => cases x <;> cases y <;> cases a <;> cases j <;> decide
  | _ => cases a <;> cases j <;> decide
private theorem rowU_left_ne (c : Target) (a : RecipeTourColumnTM2.Bank) :
    Bank.prep .rowU≠leftSlot c a := by
  cases c with
  | wrapped x y => cases x <;> cases y <;> cases a <;> decide
  | _ => cases a <;> decide
private theorem rowV_left_ne (c : Target) (a : RecipeTourColumnTM2.Bank) :
    Bank.prep .rowV≠leftSlot c a := by
  cases c with
  | wrapped x y => cases x <;> cases y <;> cases a <;> decide
  | _ => cases a <;> decide

private theorem columns_run {w g h n : ℕ} (hg : g+1<2^w) (hh : h<2^w) (hn : n+1<2^w)
    (c : Target) (s : Stacks) (z : Register)
    (hG : s (.prep .groupG)=bits w g) (hH : s (.prep .groupH)=bits w h)
    (hcopy : s (.prep .g2)=bits w g) (hN : s (candidate c)=bits w n)
    (hclear : ∀ a b,s (.column a b)=[]) :
    ∃ k≤2*(RecipeTourColumnMachine.price w+3), ∃ z' b d t,
      Ticks (TM2.step machine) k ⟨some (.left c (.compare (.packet (.left,false)))),z,s⟩
        ⟨some (.done (.pair c b d)),z',t⟩ ∧
      output (.pair c b d) t=
        [⟨s (.prep .rowU),bits w (columnRun w g n).1⟩,⟨s (.prep .rowV),bits w (columnRun w h g).1⟩] := by
  have hg' : g<2^w := by omega
  obtain ⟨k,hk,b,t,e,hy⟩ := RecipeTourColumnTM2.encoded_column hg' hn z
  obtain ⟨u,f,hp,hf⟩ := halt_to_next (leftLayout c) (Phase.left c) (nextLeft c)
    RecipeTourColumnTM2.machine machine (fun _ => rfl) e
    (b := ⟨some (.left c (.compare (.packet (.left,false)))),z,s⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext j;rw [view _ (fun _ => rfl)];cases j <;> first | exact hG | exact hN | exact hclear _ _)
  have hval := congrFun hp (RecipeTourColumnTM2.outputBank b)
  rw [view _ (fun _ => rfl)] at hval
  have hu : u (leftSlot c (RecipeTourColumnTM2.outputBank b))=bits w (columnRun w g n).1 := hval.trans hy
  have hpres (k : Bank) (hk : ∀ j,k≠leftSlot c j) : u k=s k := hf k hk
  have hrframe (j : RecipeTourColumnTM2.Bank) : u (rightSlot j)=s (rightSlot j) :=
    hpres _ (fun a => right_left_ne c a j)
  have hr : ∀ j, project rightLayout u j=(RecipeTourColumnTM2.start (bits w h) (bits w g) (some b)).stk j := by
    intro j;rw [view _ (fun _ => rfl)]
    change u (rightSlot j)=_
    rw [hrframe]
    cases j <;> first | exact hH | exact hcopy | exact hclear _ _
  obtain ⟨l,hl,d,v,e',hy'⟩ := RecipeTourColumnTM2.encoded_column hh hg (some b)
  obtain ⟨t',f',hp',hf'⟩ := halt_to_next rightLayout (Phase.right c b) (nextRight c b)
    RecipeTourColumnTM2.machine machine (fun _ => rfl) e'
    (b := ⟨some (.right c b (.compare (.packet (.left,false)))),some b,u⟩) ⟨rfl,rfl,funext hr⟩
  have hval' := congrFun hp' (RecipeTourColumnTM2.outputBank d)
  rw [view _ (fun _ => rfl)] at hval'
  have hout := hval'.trans hy'
  change t' (rightSlot (RecipeTourColumnTM2.outputBank d))=bits w (columnRun w h g).1 at hout
  have hleft : t' (leftSlot c (RecipeTourColumnTM2.outputBank b))=u (leftSlot c (RecipeTourColumnTM2.outputBank b)) :=
    hf' _ (fun j e => right_left_ne c (RecipeTourColumnTM2.outputBank b) j e.symm)
  have hu' : t' (.prep .rowU)=s (.prep .rowU) := (hf' _ (by intro j;cases j <;> decide)).trans
    (hpres _ (rowU_left_ne c))
  have hv' : t' (.prep .rowV)=s (.prep .rowV) := (hf' _ (by intro j;cases j <;> decide)).trans
    (hpres _ (rowV_left_ne c))
  exact ⟨k+l,by omega,some d,b,d,t',ticks_join f f',by simp [output,hu',hv',hleft,hu,hout]⟩


theorem encoded_mainRead {w r u g v h : ℕ} (hr : r<2^w) (hg : g<r) (hh : h<r) (z : Register) :
    ∃ k≤RecipeTourMainReadMachine.price w+15, ∃ z' c s,
      Ticks (TM2.step machine) k (start (bits w r) (bits w u) (bits w g) (bits w v) (bits w h) z)
        ⟨some (.done c),z',s⟩ ∧
      output c s=(mainReadRun w r u g v h).1.map (RecipeTourFirstReadMachine.encode w) := by
  let R := bits w r
  let U := bits w u
  let V := bits w v
  let G := bits w g
  let H := bits w h
  let A := bits w (conditional w g h).1.1
  let B := bits w (conditional w h g).1.1
  let b := (eqRun w g h).1
  have hgg : g<2^w := by omega
  have hhh : h<2^w := by omega
  have hgp : g+1<2^w := by omega
  have hhp : h+1<2^w := by omega
  obtain ⟨k,hk,z',e⟩ := RecipeTourMainPrepTM2.encoded_prep hgg hhh R U V z
  let P := RecipeTourMainPrepTM2.owned R U V G H A B (if b then [] else G) (if b then [] else G) (if b then [] else H)
  change Ticks (TM2.step RecipeTourMainPrepTM2.machine) k _
    ⟨some (if b then .equal else .ready),z',P⟩ at e
  obtain ⟨⟨p,z'',s⟩,f,hp,hf⟩ := link_active prepLayout Phase.prep (fun _ => .invalid)
    RecipeTourMainPrepTM2.machine (by intro p hp;cases p <;> first | rfl | exact False.elim (hp rfl))
    e (by simp) (b := start R U G V H z) (by
      refine ⟨rfl,rfl,?_⟩;funext j;rw [view _ (fun _ => rfl)];rfl)
  obtain ⟨hp1,hpz,hps⟩ := hp
  change p=some (.prep (if b then .equal else .ready)) at hp1
  change z''=z' at hpz
  subst p
  subst z''
  have es : s=owned P := by
    apply framing prepLayout (fun _ => rfl) hps
    · intro j;rfl
    · intro j hj;rw [hf j hj];cases j <;> first | rfl | exact False.elim (hj _ rfl)
  rw [es] at f
  by_cases hb : b
  · have step' : TM2.step machine ⟨some (.prep (if b then .equal else .ready)),z',owned P⟩ =
        some ⟨some (.done .empty),z',owned P⟩ := by simp [hb];rfl
    exact ⟨k+1,by unfold RecipeTourMainReadMachine.price;omega,z',.empty,owned P,
      ticks_join f (ticks_one step'),by simp [output,mainReadRun,show (eqRun w g h).1=true from hb]⟩
  · have hb' : b=false := Bool.eq_false_iff.mpr hb
    have step' : TM2.step machine ⟨some (.prep (if b then .equal else .ready)),z',owned P⟩ =
        some ⟨some (.succ (.choose (.literal (.take (.literal 0))))),z',owned P⟩ := by simp [hb'];rfl
    have base := ticks_join f (ticks_one step')
    obtain ⟨l,hl,z₀,c,t,e',ho,hy⟩ := RecipeTourSuccessorTM2.encoded_successor hr hhp hgp z'
    obtain ⟨⟨p,z₁,s₁⟩,f',hp',hf'⟩ := link_active succLayout Phase.succ (fun _ => .invalid)
      RecipeTourSuccessorTM2.machine (by intro p hp;cases p <;> first | rfl | exact False.elim (hp rfl))
      e' (by simp) (b := ⟨some (.succ (.choose (.literal (.take (.literal 0))))),z',owned P⟩) (by
        refine ⟨rfl,rfl,?_⟩;funext j;rw [view _ (fun _ => rfl)]
        cases j <;> first | rfl | (rename_i k;cases k <;> (try cases_type RecipePairConditionalTM2.Bank) <;> simp [succLayout,succSlot,owned,P,hb',RecipeTourMainPrepTM2.owned,RecipeTourSuccessorTM2.start,RecipeTourSuccessorTM2.owned,RecipeTourChoiceTM2.owned,G,H]))
    obtain ⟨hp2,hpz',hps'⟩ := hp'
    change p=some (.succ (.done c)) at hp2
    change z₁=z₀ at hpz'
    subst p
    subst z₁
    have step'' : TM2.step machine ⟨some (.succ (.done c)),z₀,s₁⟩ =
        some ⟨some (nextSucc c),z₀,s₁⟩ := rfl
    have base' := ticks_join (ticks_join base f') (ticks_one step'')
    have hpres (k : Bank) (hk : ∀ j,k≠succSlot j) : s₁ k=owned P k := hf' k hk
    have hG : s₁ (.prep .groupG)=G := hpres _ (by intro j;cases j <;> (try cases_type RecipeTourChoiceTM2.Bank) <;> simp [succSlot])
    have hH : s₁ (.prep .groupH)=H := hpres _ (by intro j;cases j <;> (try cases_type RecipeTourChoiceTM2.Bank) <;> simp [succSlot])
    have hcopy : s₁ (.prep .g2)=G := by
      rw [hpres _ (by intro j;cases j <;> (try cases_type RecipeTourChoiceTM2.Bank) <;> simp [succSlot])]
      simp [owned,P,RecipeTourMainPrepTM2.owned,hb']
    have hU : s₁ (.prep .rowU)=U := hpres _ (by intro j;cases j <;> (try cases_type RecipeTourChoiceTM2.Bank) <;> simp [succSlot])
    have hV : s₁ (.prep .rowV)=V := hpres _ (by intro j;cases j <;> (try cases_type RecipeTourChoiceTM2.Bank) <;> simp [succSlot])
    have hclear : ∀ a b,s₁ (.column a b)=[] := by
      intro a b; apply hpres;intro j;cases j <;> (try cases_type RecipeTourChoiceTM2.Bank) <;> simp [succSlot]
    cases hn : (successorRun w r h g).1 with
    | none =>
      have hc : c=.absent := by
        rw [hn] at hy
        cases c <;> first | rfl | simp [RecipeTourSuccessorTM2.output,RecipeTourSuccessorTM2.outputBank] at hy
      subst c
      exact ⟨k+1+l+1,by unfold RecipeTourMainReadMachine.price RecipeTourSuccessorMachine.price at *;omega,z₀,.empty,s₁,
        base',by simp [output,mainReadRun,show (eqRun w g h).1=false from hb',hn]⟩
    | some n =>
      have hneq : h≠g := by
        intro hEq;apply hb;rw [show b=(eqRun w g h).1 from rfl,eqRun_spec hgg hhh];simp [hEq]
      have hnext : Patience.Tour.successorTarget r h g=some n :=
        (successorRun_spec hr hhp hgp).1.symm.trans hn
      have hnr : n<r := (Patience.Tour.valid_successor ⟨hh,hg,hneq⟩ hnext).2.1
      have hnp : n+1<2^w := by omega
      rw [hn] at hy
      have hc : c≠.absent := by intro he;subst c;cases hy
      have hcan : s₁ (candidate c)=bits w n := by
        have h := congrFun hps' ((RecipeTourSuccessorTM2.outputBank c).getD .order)
        rw [view _ (fun _ => rfl)] at h
        change s₁ (candidate c)=_ at h
        rw [h]
        cases c <;> first | exact False.elim (hc rfl) | exact Option.some.inj hy
      have hstart : nextSucc c=.left c (.compare (.packet (.left,false))) := by cases c <;> first | rfl | exact False.elim (hc rfl)
      rw [hstart] at base'
      obtain ⟨m,hm,z₂,a,d,s₂,g',hout⟩ := columns_run hgp hhh hnp c s₁ z₀ hG hH hcopy hcan hclear
      refine ⟨k+1+l+1+m,by unfold RecipeTourMainReadMachine.price RecipeTourSuccessorMachine.price RecipeTourColumnMachine.price at *;omega,z₂,.pair c a d,s₂,ticks_join base' g',?_⟩
      rw [hout,hU,hV]
      simp [mainReadRun,show (eqRun w g h).1=false from hb',hn,RecipeTourFirstReadMachine.encode,U,V]

noncomputable section
deriving instance Fintype for Phase
end
end Patience.Orders.Query.RecipeTourMainReadTM2
