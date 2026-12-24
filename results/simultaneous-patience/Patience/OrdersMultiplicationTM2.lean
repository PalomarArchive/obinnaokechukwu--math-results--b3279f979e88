module
public import Patience.OrdersAdditionTM2
public import Patience.OrdersStackLinker
public import Patience.OrdersMultiplicationMachineInput

/-! # Actual source schoolbook product on a finite standard stack program
The existing inner adder is linked onto the literal physical child banks.
Other multiplier banks are framed. The outer source shift, packet and
recovery steps each use at most one actual stack instruction. -/
@[expose] public section
namespace Patience.Orders.Binary.MultiplicationTM2
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := MultiplicationMachine.Config
abbrev Phase := MultiplicationMachine.Phase × AdditionMachine.Control
abbrev Register := AdditionTM2.Register

inductive Bank
  | multiplier | factor | accumulator | saved | packet | inner (bank : AdditionTM2.Bank)
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def layout : Layout AdditionTM2.Alphabet Alphabet :=
  ⟨⟨Bank.inner, fun _ _ h => Bank.inner.inj h⟩,fun _ => Equiv.refl Bool⟩

def jump (p : Phase) : Stmt := .goto (fun _ => p)
def pop (b : Bank) (p : Option Bool → Phase) : Stmt := .pop b (fun _ x => x) (.goto p)
def push (b : Bank) (x : Bool) (p : Phase) : Stmt := .push b (fun _ => x) (jump p)
def inner : AdditionTM2.Phase → Phase := fun p => (.inner,p)

def machine : Phase → Stmt
  | ⟨.initRead,p⟩ => pop .factor (fun | none => ⟨.initRestoreRead,p⟩ | some x => ⟨.initSave x,p⟩)
  | ⟨.initSave x,p⟩ => push .saved x ⟨.initZero,p⟩
  | ⟨.initZero,p⟩ => push .accumulator false ⟨.initRead,p⟩
  | ⟨.initRestoreRead,p⟩ => pop .saved (fun | none => ⟨.digit,p⟩ | some x => ⟨.initRestoreWrite x,p⟩)
  | ⟨.initRestoreWrite x,p⟩ => push .factor x ⟨.initRestoreRead,p⟩
  | ⟨.digit,p⟩ => pop .multiplier (fun | none => ⟨.done,p⟩ | some x => ⟨.shift x,p⟩)
  | ⟨.shift b,p⟩ => push .accumulator false ⟨.packFactor b,p⟩
  | ⟨.packFactor b,p⟩ => pop .factor (fun | none => ⟨.discardTop,p⟩ | some y => ⟨.packAcc b y,p⟩)
  | ⟨.packAcc b y,p⟩ => pop .accumulator (fun | none => ⟨.malformed,p⟩ | some x => ⟨.saveFactor b x y,p⟩)
  | ⟨.saveFactor b x y,p⟩ => push .saved y ⟨.putX b x y,p⟩
  | ⟨.putX b x y,p⟩ => push .packet x ⟨.putMasked b y,p⟩
  | ⟨.putMasked b y,p⟩ => push .packet (b && y) ⟨.packFactor b,p⟩
  | ⟨.discardTop,p⟩ => pop .accumulator (fun | none => ⟨.malformed,p⟩ | some _ => ⟨.packetRead,p⟩)
  | ⟨.packetRead,p⟩ => pop .packet (fun | none => ⟨.factorRead,p⟩ | some x => ⟨.packetWrite x,p⟩)
  | ⟨.packetWrite x,p⟩ => push (.inner .input) x ⟨.packetRead,p⟩
  | ⟨.factorRead,p⟩ => pop .saved (fun | none => ⟨.launch,p⟩ | some x => ⟨.factorWrite x,p⟩)
  | ⟨.factorWrite x,p⟩ => push .factor x ⟨.factorRead,p⟩
  | ⟨.launch,_⟩ => jump ⟨.inner,.read true⟩
  | ⟨.inner,.done⟩ => jump ⟨.payloadRead,.done⟩
  | ⟨.inner,p⟩ => relocate layout inner (fun _ => ⟨.inner,.malformed⟩) (AdditionTM2.machine p)
  | ⟨.payloadRead,p⟩ => pop (.inner .output) (fun | none => ⟨.accumulatorRead,p⟩ | some b => ⟨.payloadWrite b,p⟩)
  | ⟨.payloadWrite b,p⟩ => push .packet b ⟨.payloadRead,p⟩
  | ⟨.accumulatorRead,p⟩ => pop .packet (fun | none => ⟨.digit,p⟩ | some x => ⟨.accumulatorWrite x,p⟩)
  | ⟨.accumulatorWrite b,p⟩ => push .accumulator b ⟨.accumulatorRead,p⟩
  | ⟨.done,_⟩ | ⟨.malformed,_⟩ => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .multiplier => c.multiplier
  | .factor => c.factor
  | .accumulator => c.accumulator
  | .saved => c.saved
  | .packet => c.packet
  | .inner k => AdditionTM2.bank c.sub k

def active (c : Source) (r : Register) : Cfg := ⟨some (c.pc,c.sub.pc),r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

def terminal : MultiplicationMachine.Phase → Bool
  | .done | .malformed => true
  | _ => false

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  rcases p with ⟨p,q⟩
  cases p with
  | inner =>
    cases q <;> first | exact Nat.zero_le _ |
      simp only [machine,relocate_calls]; exact AdditionTM2.stack_calls _
  | _ => first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : terminal c.pc=true) (n : ℕ) :
    MultiplicationMachine.run n c=c := by
  have eh : MultiplicationMachine.step c=c := by
    rcases c with ⟨p,m,f,a,s,b,i⟩
    cases p <;> simp [terminal] at h <;> rfl
  induction n with
  | zero => rfl
  | succ n ih => simpa only [MultiplicationMachine.run,eh] using ih

theorem halting (c : Source) (r : Register) (h : terminal c.pc=true) :
    TM2.step machine (active c r)=some (halted c r) := by
  rcases c with ⟨p,m,f,a,s,b,i⟩
  cases p <;> simp [terminal] at h <;> rfl

private theorem project_inner (c : Source) : project layout (bank c)=AdditionTM2.bank c.sub := by
  funext k
  change (AdditionTM2.bank c.sub k).map id=_
  rw [List.map_id_fun];rfl

theorem inner_refines (c : Source) (r : Register) (h : c.pc=.inner)
    (hd : AdditionTM2.terminal c.sub.pc=false) :
    ∃ r', TM2.step machine (active c r)=some (active (MultiplicationMachine.step c) r') := by
  obtain ⟨r',hr⟩ := AdditionTM2.step_refines c.sub r hd
  let dummy : Phase → Stmt := fun p => relocate layout inner (fun _ => ⟨.inner,.malformed⟩)
    (AdditionTM2.machine p.2)
  have hcall : TM2.step AdditionTM2.machine
      ⟨some c.sub.pc,r,project layout (bank c)⟩=some (AdditionTM2.active (AdditionMachine.step c.sub) r') := by
    rw [project_inner]
    exact hr
  obtain ⟨q,hq,hl,hv,hs,hF⟩ := relocate_source_step layout inner (fun _ => ⟨.inner,.malformed⟩)
    AdditionTM2.machine dummy (fun _ => rfl) c.sub.pc (bank c) r _ hcall
  have hcode : machine (c.pc,c.sub.pc)=dummy (c.pc,c.sub.pc) := by
    rw [h]
    cases e : c.sub.pc <;> simp only [e,AdditionTM2.terminal,reduceCtorEq] at hd
    all_goals rfl
  have hd0 : ¬c.sub.pc=.done := by intro e; rw [e] at hd; contradiction
  have he : MultiplicationMachine.step c={c with sub := AdditionMachine.step c.sub} := by
    simp only [MultiplicationMachine.step,h,hd0,ite_false]
  refine ⟨r',?_⟩
  change some (TM2.stepAux (machine (c.pc,c.sub.pc)) r (bank c))=_
  rw [hcode,he]
  have hq' : TM2.stepAux (dummy (c.pc,c.sub.pc)) r (bank c)=q := Option.some.inj hq
  rw [hq']
  apply congrArg some
  rcases q with ⟨p,u,t⟩
  change p=some (.inner,(AdditionMachine.step c.sub).pc) at hl
  change u=r' at hv
  subst p
  subst u
  have hBank : t=bank {c with sub := AdditionMachine.step c.sub} := by
    funext k
    cases k with
    | inner k =>
      have e := congrFun hs k
      change (t (.inner k)).map id=_ at e
      rw [List.map_id_fun] at e
      exact e
    | _ =>
      apply hF
      intro j e
      cases e
  simp only [hBank,active,h]

theorem step_refines (c : Source) (r : Register) (h : terminal c.pc=false) :
    ∃ r', TM2.step machine (active c r)=some (active (MultiplicationMachine.step c) r') := by
  rcases c with ⟨p,m,f,a,s,b,i⟩
  cases p <;> simp only [terminal,reduceCtorEq] at h
  · refine ⟨f.head?,?_⟩
    cases f <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨s.head?,?_⟩
    cases s <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨m.head?,?_⟩
    cases m <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨f.head?,?_⟩
    cases f <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨a.head?,?_⟩
    cases a <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨a.head?,?_⟩
    cases a <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨b.head?,?_⟩
    cases b <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨s.head?,?_⟩
    cases s <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · exact ⟨r,rfl⟩
  · by_cases hd : i.pc=.done
    · refine ⟨r,?_⟩
      simp only [active,TM2.step,machine,hd,jump,TM2.stepAux,MultiplicationMachine.step,ite_true,Option.some.injEq]
      congr 1
    · by_cases hm : i.pc=.malformed
      · refine ⟨r,?_⟩
        simp only [active,TM2.step,machine,hm,relocate,AdditionTM2.machine,TM2.stepAux,MultiplicationMachine.step,
          reduceCtorEq,ite_false,AdditionMachine.step]
      · apply inner_refines _ _ rfl
        cases hi : i.pc <;> simp_all [AdditionTM2.terminal]
  · rcases i with ⟨p,i,s,xs⟩
    refine ⟨xs.head?,?_⟩
    cases xs <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨b.head?,?_⟩
    cases b <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,MultiplicationMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : terminal (MultiplicationMachine.run n c).pc=true) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v) (halted (MultiplicationMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    cases hc : terminal c.pc
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (MultiplicationMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩


theorem encoded_product (w x y : ℕ) (hx : x<2^w) (hy : y<2^w) (hxy : x*y<2^w) (r : Register) :
    ∃ n≤20*w^2+17*w+4, ∃ z,
      Ticks (TM2.step machine) n (active (MultiplicationMachine.start (bits w x).reverse (bits w y)) r)
        (halted ⟨.done,[],bits w y,bits w (x*y),[],[],MultiplicationMachine.cleanInner⟩ z) := by
  let start := MultiplicationMachine.start (bits w x).reverse (bits w y)
  have h := MultiplicationMachine.mulW_input_value w x y hx hy hxy
  have hd : terminal (MultiplicationMachine.run (MultiplicationMachine.productPrice w w) start).pc=true := by
    change terminal (MultiplicationMachine.run (MultiplicationMachine.productPrice w w)
      (MultiplicationMachine.start (bits w x).reverse (bits w y))).pc=true
    rw [h];rfl
  obtain ⟨n,hn,z,ht⟩ := actual_execution _ start r hd
  change Ticks (TM2.step machine) n (active start r)
    (halted (MultiplicationMachine.run (MultiplicationMachine.productPrice w w)
      (MultiplicationMachine.start (bits w x).reverse (bits w y))) z) at ht
  rw [h] at ht
  rw [MultiplicationMachine.sameWidth_price] at hn
  exact ⟨n,by omega,z,ht⟩

end Patience.Orders.Binary.MultiplicationTM2
