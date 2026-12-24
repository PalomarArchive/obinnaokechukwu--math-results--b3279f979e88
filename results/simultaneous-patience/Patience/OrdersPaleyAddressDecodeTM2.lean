module
public import Patience.OrdersPaleyAddressDecodeCorrect
public import Patience.OrdersDivisionTM2
public import Patience.OrdersDecodedPaleyQueryRefinement
public import Patience.OrdersStackRegisterLinker

/-! # Actual Paley binary address decoder on mixed finite alphabets.
The predecessor scan, unary count, original long division, remainder
trit extraction and quotient/output reversals are all physical. -/
@[expose] public section
namespace Patience.Orders.Query.PaleyAddressDecodeTM2
open Turing Patience.Orders.Binary Patience.Orders.FieldSearch StackLinker StackRegisterLinker
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := PaleyAddressDecodeMachine.Config
abbrev Phase := PaleyAddressDecodeMachine.Control
abbrev Register := Option Bool × Option K
inductive Bank | input | count | div (b : DivisionTM2.Bank) | work | out
deriving DecidableEq, Repr, Fintype
def Alphabet : Bank → Type
  | .input | .div _ => Bool | .count => Unit | .work | .out => K
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def regView : RegisterView DivisionTM2.Register Register :=
  ⟨Prod.fst,fun v => (v,none),fun _ => rfl⟩
def divLayout : Layout DivisionTM2.Alphabet Alphabet :=
  ⟨⟨Bank.div,fun _ _ h => Bank.div.inj h⟩,fun _ => Equiv.refl Bool⟩
def jump (p : Phase) : Stmt := .goto (fun _ => p)
def popInput (f : Option Bool → Phase) : Stmt :=
  .pop .input (fun _ x => (x,none)) (.goto (fun v => f v.1))
def popDiv (b : DivisionTM2.Bank) (f : Option Bool → Phase) : Stmt :=
  .pop (.div b) (fun _ x => (x,none)) (.goto (fun v => f v.1))
def popCount (e p : Phase) : Stmt :=
  .pop .count (fun _ x => (x.map (fun _ => false),none)) (.goto (fun | (none,_) => e | _ => p))
def popWork (f : Option K → Phase) : Stmt :=
  .pop .work (fun _ x => (none,x)) (.goto (fun v => f v.2))
def pushDiv (b : DivisionTM2.Bank) (x : Bool) (p : Phase) : Stmt :=
  .push (.div b) (fun _ => x) (jump p)
def pushWork (x : K) (p : Phase) : Stmt := .push .work (fun _ => x) (jump p)
def pushOut (x : K) (p : Phase) : Stmt := .push .out (fun _ => x) (jump p)
def inner (p : DivisionTM2.Phase) : Phase := (.divide,p.1,p.2)

def machine : Phase → Stmt
  | (.pred b,p,q) => popInput (fun
      | none => (if b then .clearInfDividend else .removePad,p,q)
      | some x => (.savePred (cell x false b).2 (cell x false b).1,p,q))
  | (.savePred b d,p,q) => pushDiv .dividend d (.pad b,p,q)
  | (.pad b,p,q) => pushDiv .divisor false (.pred b,p,q)
  | (.removePad,p,q) => popDiv .divisor (fun | none => (.invalid,p,q) | some _ => (.oneHigh,p,q))
  | (.oneHigh,p,q) => pushDiv .divisor true (.oneLow,p,q)
  | (.oneLow,p,q) => pushDiv .divisor true (.next,p,q)
  | (.clearInfDividend,p,q) => popDiv .dividend (fun | none => (.clearInfDivisor,p,q) | some _ => (.clearInfDividend,p,q))
  | (.clearInfDivisor,p,q) => popDiv .divisor (fun | none => (.clearInfCount,p,q) | some _ => (.clearInfDivisor,p,q))
  | (.clearInfCount,p,q) => popCount (.done false,p,q) (.clearInfCount,p,q)
  | (.next,p,q) => popCount (.reverseOut,p,q) (.divide,p,q)
  | (.divide,.done,q) => jump (.low,.done,q)
  | (.divide,.malformed,q) => jump (.divide,.malformed,q)
  | (.divide,p,q) => .load (fun v => regView.put v.1) (relocate divLayout inner (fun _ => (.invalid,p,q))
      (liftStmt regView (DivisionTM2.machine (p,q))))
  | (.low,p,q) => popDiv .remainder (fun | none => (.invalid,p,q) | some b => (.high b,p,q))
  | (.high lo,p,q) => popDiv .remainder (fun
      | none => (.invalid,p,q)
      | some hi => (if hi && lo then .invalid else .clearRem (if hi then 2 else if lo then 1 else 0),p,q))
  | (.clearRem d,p,q) => popDiv .remainder (fun | none => (.pushTrit d,p,q) | some _ => (.clearRem d,p,q))
  | (.pushTrit d,p,q) => pushWork d (.reverseQ,p,q)
  | (.reverseQ,p,q) => popDiv .quotient (fun | none => (.next,.initRead,q) | some x => (.putQ x,p,q))
  | (.putQ b,p,q) => pushDiv .dividend b (.reverseQ,p,q)
  | (.reverseOut,p,q) => popWork (fun | none => (.done true,p,q) | some d => (.putOut d,p,q))
  | (.putOut d,p,q) => pushOut d (.reverseOut,p,q)
  | (.done b,_,_) => .load (fun _ => (some b,none)) .halt
  | (.invalid,_,_) => .load (fun _ => (none,none)) .halt

def bank (c : Source) : (k : Bank) → List (Alphabet k)
  | .input => c.input | .count => c.count | .div b => DivisionTM2.bank c.div b | .work => c.work | .out => c.out
def active (c : Source) (v : Register) : Cfg := ⟨some (PaleyAddressDecodeMachine.control c),v,bank c⟩
def result : PaleyAddressDecodeMachine.Phase → Register
  | .done b => (some b,none) | _ => (none,none)
def halted (c : Source) : Cfg := ⟨none,result c.phase,bank c⟩
def terminal : PaleyAddressDecodeMachine.Phase → Bool | .done _ | .invalid => true | _ => false

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  rcases p with ⟨p,q,r⟩
  cases p <;> try (first | exact le_rfl | exact Nat.zero_le _)
  cases q <;> first | exact Nat.zero_le _ |
    (simp only [machine,stackCalls,relocate_calls,lift_calls]; exact DivisionTM2.stack_calls _)

private theorem div_project (c : Source) : project divLayout (bank c)=DivisionTM2.bank c.div := by
  funext k
  change List.map id (DivisionTM2.bank c.div k)=DivisionTM2.bank c.div k
  rw [List.map_id_fun];rfl

private theorem div_step (c : Source) (v : Register) (hp : c.phase=.divide)
    (hn : c.div.pc≠.done) (hm : c.div.pc≠.malformed) :
    ∃ v', TM2.step machine (active c v)=some (active (PaleyAddressDecodeMachine.step c) v') := by
  have hterm : DivisionTM2.terminal c.div.pc=false := by cases h : c.div.pc <;> simp_all [DivisionTM2.terminal]
  obtain ⟨r',h⟩ := DivisionTM2.step_refines c.div v.1 hterm
  have he : TM2.stepAux (DivisionTM2.machine (c.div.pc,c.div.sub.pc)) v.1 (DivisionTM2.bank c.div)=
      DivisionTM2.active (DivisionMachine.step c.div) r' := Option.some.inj h
  have hLift := lift_aux regView (DivisionTM2.machine (c.div.pc,c.div.sub.pc)) v.1 (DivisionTM2.bank c.div)
  rw [he] at hLift
  have hRel := relocate_step divLayout inner (fun _ => (.invalid,c.div.pc,c.div.sub.pc))
    (liftStmt regView (DivisionTM2.machine (c.div.pc,c.div.sub.pc))) (bank c) (regView.put v.1)
  rw [div_project,hLift] at hRel
  let next := TM2.stepAux (relocate divLayout inner (fun _ => (.invalid,c.div.pc,c.div.sub.pc))
    (liftStmt regView (DivisionTM2.machine (c.div.pc,c.div.sub.pc)))) (regView.put v.1) (bank c)
  have hcode : machine (.divide,c.div.pc,c.div.sub.pc)=.load (fun v => regView.put v.1)
      (relocate divLayout inner (fun _ => (.invalid,c.div.pc,c.div.sub.pc))
        (liftStmt regView (DivisionTM2.machine (c.div.pc,c.div.sub.pc)))) := by
    cases hc : c.div.pc <;> first | exact False.elim (hn hc) | exact False.elim (hm hc) | rfl
  have hM : TM2.step machine (active c v)=some next := by
    unfold active PaleyAddressDecodeMachine.control
    rw [hp]
    change some (TM2.stepAux (machine (.divide,c.div.pc,c.div.sub.pc)) v (bank c))=some next
    rw [hcode]
    rfl
  have e : PaleyAddressDecodeMachine.step c={c with div := DivisionMachine.step c.div} := by
    simp [PaleyAddressDecodeMachine.step,hp,hn]
  rw [e]
  refine ⟨regView.put r',?_⟩
  rw [hM]
  apply congrArg some
  have ext {a b : Cfg} (h1 : a.l=b.l) (h2 : a.var=b.var) (h3 : a.stk=b.stk) : a=b := by
    cases a; cases b; cases h1; cases h2; cases h3; rfl
  apply ext
  · simpa only [active,PaleyAddressDecodeMachine.control,hp,liftCfg,DivisionTM2.active,Label,inner] using hRel.1
  · exact hRel.2.1
  · funext k
    cases k with
    | div b =>
      have h' := congrFun hRel.2.2 b
      change List.map id (next.stk (.div b))=DivisionTM2.bank (DivisionMachine.step c.div) b at h'
      rwa [List.map_id_fun] at h'
    | _ =>
      exact relocate_frame divLayout inner (fun _ => (.invalid,c.div.pc,c.div.sub.pc))
        (liftStmt regView (DivisionTM2.machine (c.div.pc,c.div.sub.pc))) (bank c) (regView.put v.1) _ (by intro b; exact Bank.noConfusion)

theorem step_refines (c : Source) (v : Register) (h : terminal c.phase=false) :
    ∃ v', TM2.step machine (active c v)=some (active (PaleyAddressDecodeMachine.step c) v') := by
  rcases c with ⟨p,x,n,d,w,o⟩
  cases p <;> simp only [terminal,reduceCtorEq] at h
  · refine ⟨(x.head?,none),?_⟩
    cases x
    all_goals simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,popInput,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,pushDiv,jump,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,pushDiv,jump,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · rcases d with ⟨pc,dv,ds,dq,dr,sv,pk,sub⟩
    refine ⟨(ds.head?,none),?_⟩
    cases ds <;> simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,popDiv,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,pushDiv,jump,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,pushDiv,jump,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · rcases d with ⟨pc,dv,ds,dq,dr,sv,pk,sub⟩
    refine ⟨(dv.head?,none),?_⟩
    cases dv <;> simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,popDiv,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · rcases d with ⟨pc,dv,ds,dq,dr,sv,pk,sub⟩
    refine ⟨(ds.head?,none),?_⟩
    cases ds <;> simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,popDiv,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · refine ⟨(n.head?.map (fun _ => false),none),?_⟩
    cases n
    all_goals simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,popCount,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨(n.head?.map (fun _ => false),none),?_⟩
    cases n
    all_goals simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,popCount,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · by_cases hd : d.pc=.done
    · refine ⟨v,?_⟩
      simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,hd,jump,TM2.stepAux,PaleyAddressDecodeMachine.step,ite_true]; rfl
    · by_cases hm : d.pc=.malformed
      · rcases d with ⟨pc,dv,ds,dq,dr,sv,pk,sub⟩
        change pc=.malformed at hm
        subst pc
        exact ⟨v,rfl⟩
      · exact div_step _ v rfl hd hm
  · rcases d with ⟨pc,dv,ds,dq,dr,sv,pk,sub⟩
    refine ⟨(dr.head?,none),?_⟩
    cases dr <;> simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,popDiv,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · rcases d with ⟨pc,dv,ds,dq,dr,sv,pk,sub⟩
    refine ⟨(dr.head?,none),?_⟩
    cases dr <;> simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,popDiv,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · rcases d with ⟨pc,dv,ds,dq,dr,sv,pk,sub⟩
    refine ⟨(dr.head?,none),?_⟩
    cases dr <;> simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,popDiv,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,pushWork,jump,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · rcases d with ⟨pc,dv,ds,dq,dr,sv,pk,sub⟩
    refine ⟨(dq.head?,none),?_⟩
    cases dq <;> simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,popDiv,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,pushDiv,jump,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · refine ⟨(none,w.head?),?_⟩
    cases w
    all_goals simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,popWork,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,PaleyAddressDecodeMachine.control,TM2.step,machine,pushOut,jump,TM2.stepAux,PaleyAddressDecodeMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl

theorem source_still {c : Source} (h : terminal c.phase=true) (n : ℕ) : PaleyAddressDecodeMachine.run n c=c := by
  have e : PaleyAddressDecodeMachine.step c=c := by
    rcases c with ⟨p,x,n,d,w,o⟩
    cases p <;> simp [terminal] at h <;> rfl
  induction n with
  | zero => rfl
  | succ n ih => simpa only [PaleyAddressDecodeMachine.run,e] using ih

theorem halting (c : Source) (v : Register) (h : terminal c.phase=true) :
    TM2.step machine (active c v)=some (halted c) := by
  rcases c with ⟨p,x,n,d,w,o⟩
  cases p <;> simp [terminal] at h <;> rfl

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : terminal (PaleyAddressDecodeMachine.run n c).phase=true) :
    ∃ k≤n+1, Ticks (TM2.step machine) k (active c v) (halted (PaleyAddressDecodeMachine.run n c)) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,ticks_one (halting c v h)⟩
  | succ n ih =>
    cases hc : terminal c.phase with
    | false =>
      obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,t⟩ := ih (PaleyAddressDecodeMachine.step c) v' h
      exact ⟨k+1,by omega,.cons e t⟩
    | true =>
      have e := source_still hc (n+1)
      exact ⟨1,by omega,by rw [e]; exact ticks_one (halting c v hc)⟩

theorem encoded_decode {w a : ℕ} (hw : 3<2^w) (x : Fin (3^a+1)) (hx : x.val<2^w) (v : Register) :
    ∃ k≤PaleyAddressDecodeMachine.decodePrice w a+1, ∃ c,
      Ticks (TM2.step machine) k (active (PaleyAddressDecodeMachine.start (bits w x.val) (List.replicate a ())) v)
      (halted c) ∧ c.phase=.done (decodeWord a x).isSome ∧
      c.input=[] ∧ c.count=[] ∧ c.work=[] ∧ PaleyAddressDecodeMachine.result c=(decodeWord a x).map TernaryIterator.encode := by
  obtain ⟨n,hn,e,hI,hC,hW,hR⟩ := PaleyAddressDecodeMachine.decodeWord_input hw x hx
  have hh : terminal (PaleyAddressDecodeMachine.run n (PaleyAddressDecodeMachine.start (bits w x.val) (List.replicate a ()))).phase=true := by rw [e];rfl
  obtain ⟨k,hk,t⟩ := actual_execution n _ v hh
  exact ⟨k,by omega,_,t,e,hI,hC,hW,hR⟩

theorem encoded_decode_frame {w a : ℕ} (hw : 3<2^w) (x : Fin (3^a+1)) (hx : x.val<2^w) (v : Register) :
    ∃ k≤PaleyAddressDecodeMachine.decodePrice w a+1, ∃ c,
      Ticks (TM2.step machine) k (active (PaleyAddressDecodeMachine.start (bits w x.val) (List.replicate a ())) v)
      (halted c) ∧ c.phase=.done (decodeWord a x).isSome ∧ c.count=[] ∧
      c.out=((decodeWord a x).map TernaryIterator.encode).getD [] := by
  obtain ⟨n,hn,e,hC,hR⟩ := DecodedPaleyQueryMachine.decode_frame hw x hx
  have hh : terminal (PaleyAddressDecodeMachine.run n (PaleyAddressDecodeMachine.start (bits w x.val) (List.replicate a ()))).phase=true := by rw [e];rfl
  obtain ⟨k,hk,t⟩ := actual_execution n _ v hh
  exact ⟨k,by omega,_,t,e,hC,hR⟩

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite _

end Patience.Orders.Query.PaleyAddressDecodeTM2
