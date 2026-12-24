module
public import Patience.OrdersRecipeTourSuccessorMachine
public import Patience.OrdersRecipeTourChoiceTM2
public import Patience.OrdersRecipeTourWrapTM2

/-! # Actual successor continuation on physical owners, including absent target. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourSuccessorTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
open RecipeTourChoiceTM2 (Kind)

abbrev Register := Option Bool
inductive Result | absent | keep | incremented | wrapped (right wrap : Bool)
deriving DecidableEq, Repr, Fintype
inductive Bank | order | choice (b : RecipeTourChoiceTM2.Bank)
  | wrap (b : RecipeTourWrapTM2.Bank) | inc (b : RecipeTourIncrementTM2.Bank)
  | eq (b : RecipeTourEqualityTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool
inductive Phase | choose (p : RecipeTourChoiceTM2.Phase) | wrap (right : Bool) (p : RecipeTourWrapTM2.Phase)
  | inc (p : RecipeTourIncrementTM2.Phase) | eq (p : RecipeTourEqualityTM2.Phase) | done (r : Result) | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def wrapSlot (right : Bool) : RecipeTourWrapTM2.Bank → Bank
  | .order => .order
  | .inc .source => .choice (if right then .rightInput else .leftInput)
  | b => .wrap b
def incSlot : RecipeTourIncrementTM2.Bank → Bank
  | .source => .choice .leftInput | b => .inc b
def eqSlot : RecipeTourEqualityTM2.Bank → Bank
  | .left => .inc .out | .right => .order | b => .eq b
def choiceLayout : Layout RecipeTourChoiceTM2.Alphabet Alphabet :=
  ⟨⟨Bank.choice,fun _ _ h => Bank.choice.inj h⟩,fun _ => Equiv.refl Bool⟩
def wrapLayout (right : Bool) : Layout RecipeTourWrapTM2.Alphabet Alphabet :=
  ⟨⟨wrapSlot right,by intro a b h;cases right <;> cases a <;> cases b <;> (try cases_type RecipeTourIncrementTM2.Bank) <;> (try cases_type RecipeTourIncrementTM2.Bank) <;> simp_all [wrapSlot]⟩,fun _ => Equiv.refl Bool⟩
def incLayout : Layout RecipeTourIncrementTM2.Alphabet Alphabet :=
  ⟨⟨incSlot,by intro a b h;cases a <;> cases b <;> simp_all [incSlot]⟩,fun _ => Equiv.refl Bool⟩
def eqLayout : Layout RecipeTourEqualityTM2.Alphabet Alphabet :=
  ⟨⟨eqSlot,by intro a b h;cases a <;> cases b <;> simp_all [eqSlot]⟩,fun _ => Equiv.refl Bool⟩

def nextChoice : Kind → Phase
  | .wrapJ => .wrap true (.increment (.literal (.take (.literal 1))))
  | .wrapI => .wrap false (.increment (.literal (.take (.literal 1))))
  | .incI => .inc (.literal (.take (.literal 1)))
  | .keepI => .done .keep
def nextWrap (right : Bool) : Register → Phase
  | some b => .done (.wrapped right b) | none => .invalid
def nextEq : Register → Phase
  | some true => .done .absent | some false => .done .incremented | none => .invalid
def machine : Phase → Stmt
  | .choose (.done k) => .goto (fun _ => nextChoice k)
  | .choose p => relocate choiceLayout Phase.choose (fun _ => .invalid) (RecipeTourChoiceTM2.machine p)
  | .wrap b p => relocate (wrapLayout b) (Phase.wrap b) (nextWrap b) (RecipeTourWrapTM2.machine p)
  | .inc p => relocate incLayout Phase.inc (fun _ => .eq (.forward (.packet (.left,false)))) (RecipeTourIncrementTM2.machine p)
  | .eq p => relocate eqLayout Phase.eq nextEq (RecipeTourEqualityTM2.machine p)
  | .done _ | .invalid => .halt

def owned (r : List Bool) (c : RecipeTourChoiceTM2.Stacks) : Stacks
  | .order => r | .choice b => c b | _ => []
def start (r i j : List Bool) (v : Register) : Cfg :=
  ⟨some (.choose (.literal (.take (.literal 0)))),v,owned r (RecipeTourChoiceTM2.owned i j [] (fun _ => []))⟩
def outputBank : Result → Option Bank
  | .absent => none | .keep => some (.choice .leftInput) | .incremented => some (.inc .out)
  | .wrapped b c => some (wrapSlot b (RecipeTourWrapTM2.outputBank c))
def output (r : Result) (s : Stacks) := (outputBank r).map s

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | choose p =>
    cases p with
    | literal p => change stackCalls (relocate choiceLayout Phase.choose (fun _ => .invalid) (RecipeTourChoiceTM2.machine (.literal p)))≤1;rw [relocate_calls];exact RecipeTourChoiceTM2.stack_calls _
    | test n p => change stackCalls (relocate choiceLayout Phase.choose (fun _ => .invalid) (RecipeTourChoiceTM2.machine (.test n p)))≤1;rw [relocate_calls];exact RecipeTourChoiceTM2.stack_calls _
    | _ => exact Nat.zero_le _
  | wrap b p => rw [machine,relocate_calls];exact RecipeTourWrapTM2.stack_calls p
  | inc p => rw [machine,relocate_calls];exact RecipeTourIncrementTM2.stack_calls p
  | eq p => rw [machine,relocate_calls];exact RecipeTourEqualityTM2.stack_calls p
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

private theorem wrapped_run {w r i j : ℕ} (hr : r<2^w) (hi : i+1<2^w) (hj : j+1<2^w)
    (b : Bool) (s : RecipeTourChoiceTM2.Stacks) (hs : s .leftInput=bits w i) (ht : s .rightInput=bits w j)
    (v : Register) :
    ∃ k≤RecipeTourWrapMachine.price w+4, ∃ z c t,
      Ticks (TM2.step machine) k ⟨some (.wrap b (.increment (.literal (.take (.literal 1))))),v,owned (bits w r) s⟩
        ⟨some (.done (.wrapped b c)),z,t⟩ ∧ t .order=bits w r ∧
      output (.wrapped b c) t=some (bits w (wrapRun w r (if b then j else i)).1) := by
  have h : (if b then j else i)+1<2^w := by cases b <;> assumption
  obtain ⟨k,hk,c,t,e,ho,hy⟩ := RecipeTourWrapTM2.encoded_wrap hr h v
  obtain ⟨u,f,hp,hf⟩ := halt_to_next (wrapLayout b) (Phase.wrap b) (nextWrap b)
    RecipeTourWrapTM2.machine machine (fun _ => rfl) e
    (b := ⟨some (.wrap b (.increment (.literal (.take (.literal 1))))),v,owned (bits w r) s⟩) (by
      refine ⟨rfl,rfl,?_⟩
      funext b';rw [view _ (fun _ => rfl)];cases b' <;> first | rfl | (rename_i l; cases l <;> cases b <;> simp [wrapLayout,wrapSlot,owned,hs,ht,RecipeTourWrapTM2.start,RecipeTourWrapTM2.owned,RecipeTourIncrementTM2.owned]))
  have horder := congrFun hp RecipeTourWrapTM2.Bank.order
  rw [view _ (fun _ => rfl)] at horder
  have hval := congrFun hp (RecipeTourWrapTM2.outputBank c)
  rw [view _ (fun _ => rfl)] at hval
  exact ⟨k,hk,some c,c,u,f,horder.trans ho,congrArg some (hval.trans hy)⟩

private theorem increment_run {w r i : ℕ} (hr : r<2^w) (hi : i+1<2^w)
    (s : RecipeTourChoiceTM2.Stacks) (hs : s .leftInput=bits w i) (v : Register) :
    ∃ k≤68*w+40, ∃ z c t,
      Ticks (TM2.step machine) k ⟨some (.inc (.literal (.take (.literal 1)))),v,owned (bits w r) s⟩
        ⟨some (.done c),z,t⟩ ∧ t .order=bits w r ∧
      output c t= (if (eqRun w (i+1) r).1 then none else some (bits w (i+1))) := by
  obtain ⟨k,hk,z,e⟩ := RecipeTourIncrementTM2.encoded_increment hi v
  obtain ⟨t,f,hp,hf⟩ := halt_to_next incLayout Phase.inc (fun _ => .eq (.forward (.packet (.left,false))))
    RecipeTourIncrementTM2.machine machine (fun _ => rfl) e
    (b := ⟨some (.inc (.literal (.take (.literal 1)))),v,owned (bits w r) s⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext j;rw [view _ (fun _ => rfl)];cases j <;> first | rfl | exact hs)
  have ho : t .order=bits w r := hf .order (by intro j;cases j <;> decide)
  have hinc : t (.inc .out)=bits w (i+1) := by
    have h := congrFun hp RecipeTourIncrementTM2.Bank.out
    rw [view _ (fun _ => rfl)] at h
    exact h
  have heq : ∀ b, project eqLayout t b=(RecipeTourEqualityTM2.start (bits w (i+1)) (bits w r) z).stk b := by
    intro b;rw [view _ (fun _ => rfl)];cases b <;> first | exact hinc | exact ho | (apply hf (.eq _) ; intro j; cases j <;> decide)
  obtain ⟨l,hl,h⟩ := RecipeTourEqualityTM2.encoded_equality hi hr z
  obtain ⟨u,g,hp',hf'⟩ := halt_to_next eqLayout Phase.eq nextEq
    RecipeTourEqualityTM2.machine machine (fun _ => rfl) h
    (b := ⟨some (.eq (.forward (.packet (.left,false)))),z,t⟩) (by
      exact ⟨rfl,rfl,funext heq⟩)
  have horder := congrFun hp' RecipeTourEqualityTM2.Bank.right
  rw [view _ (fun _ => rfl)] at horder
  have hval := congrFun hp' RecipeTourEqualityTM2.Bank.left
  rw [view _ (fun _ => rfl)] at hval
  generalize hb : (eqRun w (i+1) r).1=b at g ⊢
  cases b with
  | false => exact ⟨k+l,by omega,some false,.incremented,u,ticks_join f g,horder,congrArg some hval⟩
  | true => exact ⟨k+l,by omega,some true,.absent,u,ticks_join f g,horder,rfl⟩

theorem encoded_successor {w r i j : ℕ} (hr : r<2^w) (hi : i+1<2^w) (hj : j+1<2^w) (v : Register) :
    ∃ k≤RecipeTourSuccessorMachine.price w+8, ∃ z c s,
      Ticks (TM2.step machine) k (start (bits w r) (bits w i) (bits w j) v) ⟨some (.done c),z,s⟩ ∧
      s .order=bits w r ∧ output c s=(successorRun w r i j).1.map (bits w) := by
  have hi' : i<2^w := by omega
  have hj' : j<2^w := by omega
  obtain ⟨k,hk,z,b,s,e,hs,ht,hb⟩ := RecipeTourChoiceTM2.encoded_choice hi' hj' v
  obtain ⟨⟨p,z',t⟩,f,hp,hf⟩ := link_active choiceLayout Phase.choose (fun _ => .invalid)
    RecipeTourChoiceTM2.machine (by intro p hp;cases p <;> first | rfl | exact False.elim (hp rfl))
    e (by simp) (b := start (bits w r) (bits w i) (bits w j) v) (by
      refine ⟨rfl,rfl,?_⟩;funext j;rw [view _ (fun _ => rfl)];rfl)
  obtain ⟨hp1,hpz,hps⟩ := hp
  change p=some (.choose (.done b)) at hp1
  change z'=z at hpz
  subst p
  subst z'
  have et : t=owned (bits w r) s := by
    apply framing choiceLayout (fun _ => rfl) hps
    · intro j;rfl
    · intro j hj;rw [hf j hj];cases j <;> first | rfl | exact False.elim (hj _ rfl)
  rw [et] at f
  have e' : TM2.step machine ⟨some (.choose (.done b)),z,owned (bits w r) s⟩ =
      some ⟨some (nextChoice b),z,owned (bits w r) s⟩ := rfl
  have base := ticks_join f (ticks_one e')
  have hres := RecipeTourSuccessorMachine.continuation_eq (r:=r) hi' hj'
  rw [←hb] at hres
  cases b with
  | wrapJ =>
    obtain ⟨l,hl,u,c,t,g,ho,hout⟩ := wrapped_run hr hi hj true s hs ht z
    refine ⟨k+1+l,by unfold RecipeTourSuccessorChoice.price RecipeTourSuccessorMachine.price RecipeTourWrapMachine.price at *;omega,u,_,t,ticks_join base g,ho,?_⟩
    rw [hout,←hres];simp [RecipeTourChoiceTM2.selected,ht,RecipeTourSuccessorMachine.continuation,value_bits hj']
  | wrapI =>
    obtain ⟨l,hl,u,c,t,g,ho,hout⟩ := wrapped_run hr hi hj false s hs ht z
    refine ⟨k+1+l,by unfold RecipeTourSuccessorChoice.price RecipeTourSuccessorMachine.price RecipeTourWrapMachine.price at *;omega,u,_,t,ticks_join base g,ho,?_⟩
    rw [hout,←hres];simp [RecipeTourChoiceTM2.selected,hs,RecipeTourSuccessorMachine.continuation,value_bits hi']
  | keepI =>
    refine ⟨k+1,by unfold RecipeTourSuccessorChoice.price RecipeTourSuccessorMachine.price at *;omega,z,.keep,_,base,rfl,?_⟩
    rw [←hres];rfl
  | incI =>
    obtain ⟨l,hl,u,c,t,g,ho,hout⟩ := increment_run hr hi s hs z
    refine ⟨k+1+l,by unfold RecipeTourSuccessorChoice.price RecipeTourSuccessorMachine.price at *;omega,u,c,t,ticks_join base g,ho,?_⟩
    rw [hout,←hres];simp [RecipeTourChoiceTM2.selected,hs,RecipeTourSuccessorMachine.continuation,value_bits hi',plus_spec hi]

noncomputable section
deriving instance Fintype for Phase
end

end Patience.Orders.Query.RecipeTourSuccessorTM2
