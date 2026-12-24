module
public import Patience.OrdersConditionalTM1
public import Patience.OrdersRecipeLengthMachine

/-! # Actual stack machine for source canonical binary length and normalization
The finite alphabet has four bit stacks and one unary count stack.
A peek preserves a leading high one during trimming; a following pop
is paid on high zero. The original owned input is physically preserved
by the existing scan-and-restore code. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeLengthTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls Bounded)

abbrev Source := RecipeLengthMachine.Config
abbrev Phase := RecipeLengthMachine.Control
inductive Bank | original | saved | reversed | count | output
deriving DecidableEq, Repr, Fintype

def Alphabet : Bank → Type
  | .count => Unit
  | _ => Bool

instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .original => (inferInstance : Fintype Bool)
  | .saved => (inferInstance : Fintype Bool)
  | .reversed => (inferInstance : Fintype Bool)
  | .count => (inferInstance : Fintype Unit)
  | .output => (inferInstance : Fintype Bool)

abbrev Register := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def popBit (b : Bank) (hb : Alphabet b = Bool) (p : Option Bool → Phase) : Stmt :=
  .pop b (fun _ x => x.map (cast hb)) (.goto p)

def wireCode : SqrtSquareWireMachine.Phase → Stmt
  | .read => popBit .original rfl (fun
      | none => ⟨.wire,.restore⟩
      | some x => ⟨.wire,.save x⟩)
  | .save x => .push .saved (fun _ => x) (jump ⟨.wire,.emit x⟩)
  | .emit x => .push .reversed (fun _ => x) (jump ⟨.wire,.read⟩)
  | .restore => popBit .saved rfl (fun
      | none => ⟨.wire,.done⟩
      | some x => ⟨.wire,.put x⟩)
  | .put x => .push .original (fun _ => x) (jump ⟨.wire,.restore⟩)
  | .done => jump ⟨.skip,.done⟩

def trimCode (w : SqrtSquareWireMachine.Phase) : Stmt :=
  .peek .reversed (fun _ x => x)
    (.branch (fun x => x == some false)
      (.pop .reversed (fun v _ => v) (jump ⟨.skip,w⟩))
      (.goto (fun
        | none => ⟨.zeroBit,w⟩
        | some _ => ⟨.keep,w⟩)))

def machine : Phase → Stmt
  | ⟨.wire,w⟩ => wireCode w
  | ⟨.skip,w⟩ => trimCode w
  | ⟨.keep,w⟩ => popBit .reversed rfl (fun
      | none => ⟨.done,w⟩
      | some x => ⟨.put x,w⟩)
  | ⟨.put x,w⟩ => .push .output (fun _ => x) (jump ⟨.count,w⟩)
  | ⟨.count,w⟩ => .push .count (fun _ => ()) (jump ⟨.keep,w⟩)
  | ⟨.zeroBit,w⟩ => .push .output (fun _ => false) (jump ⟨.zeroCount,w⟩)
  | ⟨.zeroCount,w⟩ => .push .count (fun _ => ()) (jump ⟨.done,w⟩)
  | ⟨.done,_⟩ => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .original => c.wire.src
  | .saved => c.wire.saved
  | .reversed => c.wire.rev
  | .count => c.count
  | .output => c.out

def active (c : Source) (r : Register) : Cfg := ⟨some (RecipeLengthMachine.control c),r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩
instance phaseInitial : Inhabited Phase := ⟨⟨.wire,.read⟩⟩

def input (bs : List Bool) : Cfg := TM2.init Bank.original bs

theorem input_eq (bs : List Bool) : input bs=active (RecipeLengthMachine.start bs) none := by
  change (⟨_,none,Function.update default Bank.original bs⟩ : Cfg)=_
  unfold active
  congr 1
  funext k
  cases k <;> rfl

theorem input_bound (bs : List Bool) : Bounded (input bs).stk bs.length := by
  rw [input_eq]
  intro k
  cases k <;> first | exact le_rfl | exact Nat.zero_le _

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  rcases p with ⟨p,w⟩
  cases p <;> cases w <;> decide +revert

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) : RecipeLengthMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [RecipeLengthMachine.run,RecipeLengthMachine.step,h] using ih

theorem halting (c : Source) (r : Register) (h : c.pc=.done) :
    TM2.step machine (active c r)=some (halted c r) := by
  simp only [active,halted,RecipeLengthMachine.control,TM2.step,h]
  rfl

theorem step_refines (c : Source) (r : Register) (h : c.pc≠.done) :
    ∃ r', TM2.step machine (active c r)=some (active (RecipeLengthMachine.step c) r') := by
  rcases c with ⟨p,⟨w,s,y,z⟩,n,o⟩
  cases p
  · cases w
    · cases s with
      | nil =>
        refine ⟨none,?_⟩
        simp only [active,RecipeLengthMachine.control,TM2.step,machine,wireCode,popBit,
          TM2.stepAux,RecipeLengthMachine.step,SqrtSquareWireMachine.step,reduceCtorEq,ite_false,
          Option.some.injEq]
        congr 1; funext k; cases k <;> rfl
      | cons b bs =>
        refine ⟨some b,?_⟩
        simp only [active,RecipeLengthMachine.control,TM2.step,machine,wireCode,popBit,
          TM2.stepAux,RecipeLengthMachine.step,SqrtSquareWireMachine.step,reduceCtorEq,ite_false,
          Option.some.injEq]
        congr 1; funext k; cases k <;> rfl
    · refine ⟨r,?_⟩
      simp only [active,RecipeLengthMachine.control,TM2.step,machine,wireCode,jump,
        TM2.stepAux,RecipeLengthMachine.step,SqrtSquareWireMachine.step,reduceCtorEq,ite_false,
        Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
    · refine ⟨r,?_⟩
      simp only [active,RecipeLengthMachine.control,TM2.step,machine,wireCode,jump,
        TM2.stepAux,RecipeLengthMachine.step,SqrtSquareWireMachine.step,reduceCtorEq,ite_false,
        Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
    · cases y with
      | nil =>
        refine ⟨none,?_⟩
        simp only [active,RecipeLengthMachine.control,TM2.step,machine,wireCode,popBit,
          TM2.stepAux,RecipeLengthMachine.step,SqrtSquareWireMachine.step,reduceCtorEq,ite_false,
          Option.some.injEq]
        congr 1; funext k; cases k <;> rfl
      | cons b bs =>
        refine ⟨some b,?_⟩
        simp only [active,RecipeLengthMachine.control,TM2.step,machine,wireCode,popBit,
          TM2.stepAux,RecipeLengthMachine.step,SqrtSquareWireMachine.step,reduceCtorEq,ite_false,
          Option.some.injEq]
        congr 1; funext k; cases k <;> rfl
    · refine ⟨r,?_⟩
      simp only [active,RecipeLengthMachine.control,TM2.step,machine,wireCode,jump,
        TM2.stepAux,RecipeLengthMachine.step,SqrtSquareWireMachine.step,reduceCtorEq,ite_false,
        Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
    · exact ⟨r,rfl⟩
  · cases z with
    | nil => exact ⟨none,rfl⟩
    | cons x xs =>
      cases x
      · refine ⟨some false,?_⟩
        simp only [active,RecipeLengthMachine.control,TM2.step,machine,trimCode,jump,
          TM2.stepAux,RecipeLengthMachine.step,Option.some.injEq]
        change (⟨some (.skip,w),some false,Function.update
          (bank ⟨.skip,⟨w,s,y,false::xs⟩,n,o⟩) .reversed xs⟩ : Cfg)=
          ⟨some (.skip,w),some false,bank ⟨.skip,⟨w,s,y,xs⟩,n,o⟩⟩
        congr 1; funext k; cases k <;> rfl
      · exact ⟨some true,rfl⟩
  · cases z with
    | nil =>
      refine ⟨none,?_⟩
      simp only [active,RecipeLengthMachine.control,TM2.step,machine,popBit,
        TM2.stepAux,RecipeLengthMachine.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
    | cons b bs =>
      refine ⟨some b,?_⟩
      simp only [active,RecipeLengthMachine.control,TM2.step,machine,popBit,
        TM2.stepAux,RecipeLengthMachine.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,RecipeLengthMachine.control,TM2.step,machine,jump,TM2.stepAux,
      RecipeLengthMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,RecipeLengthMachine.control,TM2.step,machine,jump,TM2.stepAux,
      RecipeLengthMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,RecipeLengthMachine.control,TM2.step,machine,jump,TM2.stepAux,
      RecipeLengthMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,RecipeLengthMachine.control,TM2.step,machine,jump,TM2.stepAux,
      RecipeLengthMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · exact False.elim (h rfl)

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (RecipeLengthMachine.run n c).pc=.done) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v) (halted (RecipeLengthMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (RecipeLengthMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem encoded_length {w R : ℕ} (hR : R<2^w) :
    let s := bits w R
    ∃ n≤8*w+7, ∃ v, Ticks (TM2.step machine) n (input s)
      (halted ⟨.done,⟨.done,s,[],[]⟩,List.replicate (inputLength R) (),bits (inputLength R) R⟩ v) := by
  intro s
  obtain ⟨m,hm,h⟩ := RecipeLengthMachine.physical_length hR
  have hh : (RecipeLengthMachine.run m (RecipeLengthMachine.start s)).pc=.done := by
    rw [h]
  obtain ⟨n,hn,v,ht⟩ := actual_execution m _ none hh
  rw [h,←input_eq] at ht
  exact ⟨n,by omega,v,ht⟩

open Turing.TM2to1
open CountedTapeShuttle (TapeCfg)

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun q _ => stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def tapeInput (bs : List Bool) : TapeCfg Alphabet Phase Register :=
  TM1.init (trInit Bank.original bs)

theorem tape_input_related (bs : List Bool) : TrCfg (input bs) (tapeInput bs) :=
  trCfg_init (Γ := Alphabet) (Λ := Phase) (σ := Register) Bank.original bs

theorem encoded_one_tape {w R : ℕ} (hR : R<2^w) :
    let s := bits w R
    ∃ z : TapeCfg Alphabet Phase Register, ∃ t≤(8*w+7)*(68*w+63), ∃ v,
      TrCfg (halted ⟨.done,⟨.done,s,[],[]⟩,List.replicate (inputLength R) (),bits (inputLength R) R⟩ v) z ∧
      Ticks (TM1.step (tr machine)) t (tapeInput s) z := by
  intro s
  obtain ⟨n,hn,v,h⟩ := encoded_length hR
  have hb : Bounded (input s).stk w := by
    rw [←bits_length w R]; exact input_bound s
  obtain ⟨z,t,ht,hr,hs⟩ := CountedStackCompiler.translate_run machine h
    (tape_input_related s) w 2 hb stack_calls
  exact ⟨z,t,ht.trans (Nat.mul_le_mul hn (by omega)),v,hr,hs⟩

end Patience.Orders.Query.RecipeLengthTM2
