module
public import Patience.OrdersConditionalTM1
public import Patience.OrdersStackLinker
public import Patience.OrdersDivisionMachineInput

/-! # Exact original long division on a standard finite-stack program
The already identified conditional borrow/mux stack program is linked in place.
Outer quotient flag extraction and authentic remainder transfer use literal
finite physical stack reads/writes; no division instruction is assumed. -/
@[expose] public section
namespace Patience.Orders.Binary.DivisionTM2
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := DivisionMachine.Config
abbrev Phase := DivisionMachine.Phase × ConditionalMachine.Control
abbrev Register := ConditionalTM2.Register

inductive Bank
  | dividend | divisor | quotient | remainder | saved | packet | inner (bank : ConditionalTM2.Bank)
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def layout : Layout ConditionalTM2.Alphabet Alphabet :=
  ⟨⟨Bank.inner, fun _ _ h => Bank.inner.inj h⟩,fun _ => Equiv.refl Bool⟩

def jump (p : Phase) : Stmt := .goto (fun _ => p)
def pop (b : Bank) (p : Option Bool → Phase) : Stmt := .pop b (fun _ x => x) (.goto p)
def push (b : Bank) (x : Bool) (p : Phase) : Stmt := .push b (fun _ => x) (jump p)
def inner : ConditionalTM2.Phase → Phase := fun p => (.inner,p)

def machine : Phase → Stmt
  | ⟨.initRead,p⟩ => pop .divisor (fun | none => ⟨.initRestoreRead,p⟩ | some x => ⟨.initSave x,p⟩)
  | ⟨.initSave x,p⟩ => push .saved x ⟨.initZero,p⟩
  | ⟨.initZero,p⟩ => push .remainder false ⟨.initRead,p⟩
  | ⟨.initRestoreRead,p⟩ => pop .saved (fun | none => ⟨.digit,p⟩ | some x => ⟨.initRestoreWrite x,p⟩)
  | ⟨.initRestoreWrite x,p⟩ => push .divisor x ⟨.initRestoreRead,p⟩
  | ⟨.digit,p⟩ => pop .dividend (fun | none => ⟨.done,p⟩ | some x => ⟨.shift x,p⟩)
  | ⟨.shift b,p⟩ => push .remainder b ⟨.packDiv,p⟩
  | ⟨.packDiv,p⟩ => pop .divisor (fun | none => ⟨.discardTop,p⟩ | some d => ⟨.packRem d,p⟩)
  | ⟨.packRem d,p⟩ => pop .remainder (fun | none => ⟨.malformed,p⟩ | some x => ⟨.saveDiv x d,p⟩)
  | ⟨.saveDiv x d,p⟩ => push .saved d ⟨.putX x d,p⟩
  | ⟨.putX x d,p⟩ => push .packet x ⟨.putD d,p⟩
  | ⟨.putD d,p⟩ => push .packet d ⟨.packDiv,p⟩
  | ⟨.discardTop,p⟩ => pop .remainder (fun | none => ⟨.malformed,p⟩ | some _ => ⟨.packetRead,p⟩)
  | ⟨.packetRead,p⟩ => pop .packet (fun | none => ⟨.divisorRead,p⟩ | some x => ⟨.packetWrite x,p⟩)
  | ⟨.packetWrite x,p⟩ => push (.inner .input) x ⟨.packetRead,p⟩
  | ⟨.divisorRead,p⟩ => pop .saved (fun | none => ⟨.launch,p⟩ | some x => ⟨.divisorWrite x,p⟩)
  | ⟨.divisorWrite x,p⟩ => push .divisor x ⟨.divisorRead,p⟩
  | ⟨.launch,_⟩ => jump ⟨.inner,.left false⟩
  | ⟨.inner,.done⟩ => jump ⟨.readFlag,.done⟩
  | ⟨.inner,p⟩ => relocate layout inner (fun _ => ⟨.inner,.malformed⟩) (ConditionalTM2.machine p)
  | ⟨.readFlag,p⟩ => pop (.inner .output)
      (fun | none => ⟨.malformed,p⟩ | some b => ⟨.writeQuotient b,p⟩)
  | ⟨.writeQuotient b,p⟩ => push .quotient b ⟨.payloadRead,p⟩
  | ⟨.payloadRead,p⟩ => pop (.inner .output) (fun | none => ⟨.remainderRead,p⟩ | some b => ⟨.payloadWrite b,p⟩)
  | ⟨.payloadWrite b,p⟩ => push .packet b ⟨.payloadRead,p⟩
  | ⟨.remainderRead,p⟩ => pop .packet (fun | none => ⟨.digit,p⟩ | some x => ⟨.remainderWrite x,p⟩)
  | ⟨.remainderWrite b,p⟩ => push .remainder b ⟨.remainderRead,p⟩
  | ⟨.done,_⟩ | ⟨.malformed,_⟩ => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .dividend => c.dividend
  | .divisor => c.divisor
  | .quotient => c.quotient
  | .remainder => c.remainder
  | .saved => c.saved
  | .packet => c.packet
  | .inner k => ConditionalTM2.bank c.sub k

def active (c : Source) (r : Register) : Cfg := ⟨some (c.pc,c.sub.pc),r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

def terminal : DivisionMachine.Phase → Bool
  | .done | .malformed => true
  | _ => false

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  rcases p with ⟨p,q⟩
  cases p with
  | inner =>
    cases q <;> first | exact Nat.zero_le _ |
      simp only [machine,relocate_calls]; exact ConditionalTM1.stack_calls _
  | _ => first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : terminal c.pc=true) (n : ℕ) :
    DivisionMachine.run n c=c := by
  have eh : DivisionMachine.step c=c := by
    rcases c with ⟨p,m,f,q,a,s,b,i⟩
    cases p <;> simp [terminal] at h <;> rfl
  induction n with
  | zero => rfl
  | succ n ih => simpa only [DivisionMachine.run,eh] using ih

theorem halting (c : Source) (r : Register) (h : terminal c.pc=true) :
    TM2.step machine (active c r)=some (halted c r) := by
  rcases c with ⟨p,m,f,q,a,s,b,i⟩
  cases p <;> simp [terminal] at h <;> rfl

private theorem project_inner (c : Source) : project layout (bank c)=ConditionalTM2.bank c.sub := by
  funext k
  change (ConditionalTM2.bank c.sub k).map id=_
  rw [List.map_id_fun];rfl

theorem inner_refines (c : Source) (r : Register) (h : c.pc=.inner)
    (hd : ConditionalTM2.terminal c.sub.pc=false) :
    ∃ r', TM2.step machine (active c r)=some (active (DivisionMachine.step c) r') := by
  obtain ⟨r',hr⟩ := ConditionalTM2.step_refines c.sub r hd
  let dummy : Phase → Stmt := fun p => relocate layout inner (fun _ => ⟨.inner,.malformed⟩)
    (ConditionalTM2.machine p.2)
  have hcall : TM2.step ConditionalTM2.machine
      ⟨some c.sub.pc,r,project layout (bank c)⟩=some (ConditionalTM2.active (ConditionalMachine.step c.sub) r') := by
    rw [project_inner]
    exact hr
  obtain ⟨q,hq,hl,hv,hs,hF⟩ := relocate_source_step layout inner (fun _ => ⟨.inner,.malformed⟩)
    ConditionalTM2.machine dummy (fun _ => rfl) c.sub.pc (bank c) r _ hcall
  have hcode : machine (c.pc,c.sub.pc)=dummy (c.pc,c.sub.pc) := by
    rw [h]
    cases e : c.sub.pc <;> simp only [e,ConditionalTM2.terminal,reduceCtorEq] at hd
    all_goals rfl
  have hd0 : ¬c.sub.pc=.done := by intro e; rw [e] at hd; contradiction
  have he : DivisionMachine.step c={c with sub := ConditionalMachine.step c.sub} := by
    simp only [DivisionMachine.step,h,hd0,ite_false]
  refine ⟨r',?_⟩
  change some (TM2.stepAux (machine (c.pc,c.sub.pc)) r (bank c))=_
  rw [hcode,he]
  have hq' : TM2.stepAux (dummy (c.pc,c.sub.pc)) r (bank c)=q := Option.some.inj hq
  rw [hq']
  apply congrArg some
  rcases q with ⟨p,u,t⟩
  change p=some (.inner,(ConditionalMachine.step c.sub).pc) at hl
  change u=r' at hv
  subst p
  subst u
  have hBank : t=bank {c with sub := ConditionalMachine.step c.sub} := by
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
    ∃ r', TM2.step machine (active c r)=some (active (DivisionMachine.step c) r') := by
  rcases c with ⟨p,m,f,q,a,s,b,i⟩
  cases p <;> simp only [terminal,reduceCtorEq] at h
  · refine ⟨f.head?,?_⟩
    cases f <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨s.head?,?_⟩
    cases s <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨m.head?,?_⟩
    cases m <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨f.head?,?_⟩
    cases f <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨a.head?,?_⟩
    cases a <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨a.head?,?_⟩
    cases a <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨b.head?,?_⟩
    cases b <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨s.head?,?_⟩
    cases s <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · exact ⟨r,rfl⟩
  · by_cases hd : i.pc=.done
    · refine ⟨r,?_⟩
      simp only [active,TM2.step,machine,hd,jump,TM2.stepAux,DivisionMachine.step,ite_true,Option.some.injEq]
      congr 1
    · by_cases hm : i.pc=.malformed
      · refine ⟨r,?_⟩
        simp only [active,TM2.step,machine,hm,relocate,ConditionalTM2.machine,TM2.stepAux,DivisionMachine.step,
          reduceCtorEq,ite_false,ConditionalMachine.step]
      · apply inner_refines _ _ rfl
        cases hi : i.pc <;> simp_all [ConditionalTM2.terminal]
  · rcases i with ⟨p,i,s,d,xs⟩
    refine ⟨xs.head?,?_⟩
    cases xs <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · rcases i with ⟨p,i,s,d,xs⟩
    refine ⟨xs.head?,?_⟩
    cases xs <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨b.head?,?_⟩
    cases b <;> simp only [active,TM2.step,machine,pop,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,push,TM2.stepAux,DivisionMachine.step,Option.some.injEq]
    congr 1
    funext k; cases k with
      | inner k => cases k <;> rfl
      | _ => rfl

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : terminal (DivisionMachine.run n c).pc=true) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v) (halted (DivisionMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    cases hc : terminal c.pc
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (DivisionMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩


theorem encoded_division (w x d : ℕ) (hx : x<2^w) (hd : d<2^w) (hp : 0<d) (r : Register) :
    ∃ n≤22*w^2+42*w+9, ∃ z,
      Ticks (TM2.step machine) n (active (DivisionMachine.start (bits w x).reverse (bits (w+1) d)) r)
        (halted ⟨.done,[],bits (w+1) d,bits w (x/d),bits (w+1) (x%d),[],[],DivisionMachine.cleanInner⟩ z) := by
  let start := DivisionMachine.start (bits w x).reverse (bits (w+1) d)
  have h := DivisionMachine.pairAddress_input_correct w x d hp hd
  rw [pairAddress_spec hx hp hd] at h
  have hs : DivisionMachine.run (DivisionMachine.divisionPrice (w+1) w) start =
      ⟨.done,[],bits (w+1) d,bits w (x/d),bits (w+1) (x%d),[],[],DivisionMachine.cleanInner⟩ := h
  have ht : terminal (DivisionMachine.run (DivisionMachine.divisionPrice (w+1) w) start).pc=true := by
    rw [hs];rfl
  obtain ⟨n,hn,z,hN⟩ := actual_execution _ start r ht
  rw [hs] at hN
  rw [DivisionMachine.sameWidth_price] at hn
  exact ⟨n,by omega,z,hN⟩

end Patience.Orders.Binary.DivisionTM2
