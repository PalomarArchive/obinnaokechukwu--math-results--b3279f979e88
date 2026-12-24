module
public import Patience.OrdersCountedModulusTM2
public import Patience.OrdersSquareOuterTM2Cost
public import Patience.OrdersFieldLeafTM2
public import Patience.OrdersFullFieldCorrect

/-! Standard actual FullField controller, retaining original operands and
using the actual chosen modulus and computed difference as square inputs.
Presence and branch flags are finite control, never decoded from a model. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.FullFieldTM2
open Turing Function Patience.Orders
open Patience.Orders.Binary StackLinker StackExactStep ConditionalTM2 CountedStackCompiler
abbrev Source := FullFieldMachine.Config
abbrev Phase := FullFieldMachine.Control
abbrev Register := Option K
abbrev M := CountedModulusTM2.Bank
abbrev E := TernarySameTM2.Bank
abbrev D := TernaryDifferenceTM2.Bank
abbrev S := SquareOuterTM2.Bank
inductive Bank | mdl (b : M) | eq (b : E) | dif (b : D) | sq (b : S) | out
deriving DecidableEq, Fintype
abbrev Alphabet : Bank → Type
  | .mdl b => CountedModulusTM2.Alphabet b
  | .eq b => TernarySameTM2.Alphabet b
  | .dif b => TernaryDifferenceTM2.Alphabet b
  | .sq b => SquareOuterTM2.Alphabet b
  | .out => Bool
noncomputable instance bankSymbols : ∀ b : Bank,Fintype (Alphabet b)
  | .mdl b => CountedModulusTM2.bankSymbols b
  | .eq b => TernarySameTM2.bankSymbols b
  | .dif b => TernaryDifferenceTM2.bankSymbols b
  | .sq b => SquareOuterTM2.bankSymbols b
  | .out => inferInstanceAs (Fintype Bool)
abbrev Stacks := ∀ b : Bank,List (Alphabet b)
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev control := FullFieldMachine.control

def leftBank : Bank := .dif .left
def rightBank : Bank := .dif .right
def degreeBank : Bank := .mdl .degree
def mdlLayout : Layout CountedModulusTM2.Alphabet Alphabet :=
  ⟨⟨Bank.mdl,fun _ _ h=>Bank.mdl.inj h⟩,fun _=>Equiv.refl _⟩
def eqSlot : E → Bank
  | .left => leftBank | .right => rightBank | b => .eq b
def eqLayout : Layout TernarySameTM2.Alphabet Alphabet :=
  ⟨⟨eqSlot,by intro a b h; cases a <;> cases b <;> simp_all [eqSlot,leftBank,rightBank]⟩,
    fun b=>by cases b <;> exact Equiv.refl _⟩
def difLayout : Layout TernaryDifferenceTM2.Alphabet Alphabet :=
  ⟨⟨Bank.dif,fun _ _ h=>Bank.dif.inj h⟩,fun _=>Equiv.refl _⟩
def sqHome (b : S) : Σ j : Bank, SquareOuterTM2.Alphabet b ≃ Alphabet j :=
  if h : b=SquareOuterTM2.modulus then ⟨.mdl CountedModulusTM2.candidateBank,by subst b; exact Equiv.refl K⟩
  else if h : b=SquareOuterTM2.target then ⟨.dif .output,by subst b; exact Equiv.refl K⟩
  else ⟨.sq b,Equiv.refl _⟩
def sqSlot (b : S) : Bank := (sqHome b).1
def sqLayout : Layout SquareOuterTM2.Alphabet Alphabet :=
  ⟨⟨sqSlot,by
    intro a b h
    unfold sqSlot sqHome at h
    by_cases ha : a=SquareOuterTM2.modulus <;> by_cases hb : b=SquareOuterTM2.modulus <;>
      by_cases hc : a=SquareOuterTM2.target <;> by_cases hd : b=SquareOuterTM2.target <;>
      simp_all⟩,
    fun k=>(sqHome k).2⟩

def phaseTag (p : Phase) (q : FullFieldMachine.Phase) : Phase := (q,p.2)
def mdlTag (p : Phase) (q : CountedModulusMachine.Control) : Phase :=
  (p.1,p.2.1,p.2.2.1,q,p.2.2.2.2)
def eqTag (p : Phase) (q : TernarySameMachine.Control) : Phase :=
  (p.1,p.2.1,p.2.2.1,p.2.2.2.1,q,p.2.2.2.2.2)
def difTag (p : Phase) (q : TernaryDifferenceMachine.Control) : Phase :=
  (p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,q,p.2.2.2.2.2.2)
def sqTag (p : Phase) (q : SquareOuterMachine.Control) : Phase :=
  (p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,q)
def jump (p : Phase) (q : FullFieldMachine.Phase) : Stmt := .goto (fun _=>phaseTag p q)
def boolMarker (b : Option Bool) : Register := b.map (fun b=>if b then 1 else 0)

def machine (p : Phase) : Stmt :=
  match p.1 with
  | .modulus =>
    if p.2.2.2.1.1=.done then
      .peek (.mdl .out) (fun _ b=>boolMarker b) (.goto (fun
        | some b=>phaseTag p (if b=1 ∧ (p.2.1 && p.2.2.1)=true then .same else .emit true)
        | none=>phaseTag p (.emit true)))
    else relocate mdlLayout (mdlTag p) (fun _=>p) (CountedModulusTM2.machine p.2.2.2.1)
  | .same =>
    if p.2.2.2.2.1=.done then
      .peek (.eq .out) (fun _ b=>boolMarker b) (.goto (fun
        | none=>phaseTag p .invalid
        | some b=>phaseTag p (if b=1 then .emit false else .difference)))
    else relocate eqLayout (eqTag p) (fun _=>p) (TernarySameTM2.machine p.2.2.2.2.1)
  | .difference =>
    if p.2.2.2.2.2.1=.done then jump p .square else
      relocate difLayout (difTag p) (fun _=>p) (TernaryDifferenceTM2.machine p.2.2.2.2.2.1)
  | .square =>
    if p.2.2.2.2.2.2.1=.done then
      .peek (.sq .out) (fun _ b=>boolMarker b) (.goto (fun
        | none=>phaseTag p .invalid
        | some b=>phaseTag p (.emit (decide (b=1)))))
    else relocate sqLayout (sqTag p) (fun _=>p) (SquareOuterTM2.machine p.2.2.2.2.2.2)
  | .emit b => .push .out (fun _=>b) (jump p .done)
  | .done=>.halt
  | .invalid=>jump p .invalid

def eqBank (c : TernarySameMachine.Config) : ∀ b : E,List (TernarySameTM2.Alphabet b)
  | .left | .right => []
  | b => TernarySameTM2.bank c b
def sqBank (c : SquareOuterMachine.Config) (b : S) : List (SquareOuterTM2.Alphabet b) :=
  if b=SquareOuterTM2.modulus ∨ b=SquareOuterTM2.target then [] else SquareOuterTM2.bank c b
def bank (c : Source) : Stacks
  | .mdl b => CountedModulusTM2.bank c.mdl b
  | .eq b => eqBank c.eq b
  | .dif b => TernaryDifferenceTM2.bank c.dif b
  | .sq b => sqBank c.sq b
  | .out => c.out
def active (c : Source) (v : Register) : Cfg := ⟨some (control c),v,bank c⟩
def input (degree : List Unit) (x y : Option (List K)) (v : Register) : Cfg :=
  active (FullFieldMachine.start degree x y) v

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  rcases p with ⟨p,x,y,m,e,d,s⟩
  cases p <;> simp only [machine]
  · split
    · exact (by decide : 1≤4)
    · rw [relocate_calls]; exact (CountedModulusTM2.stack_calls m).trans (by decide)
  · split
    · exact (by decide : 1≤4)
    · rw [relocate_calls]; exact (TernarySameTM2.stack_calls e).trans (by decide)
  · split
    · exact Nat.zero_le _
    · rw [relocate_calls]; exact (TernaryDifferenceTM2.stack_calls d).trans (by decide)
  · split
    · exact (by decide : 1≤4)
    · rw [relocate_calls]; exact SquareOuterTM2.stack_calls s
  · exact (by decide : 1≤4)
  · exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem mdl_project (c : Source) : project mdlLayout (bank c)=CountedModulusTM2.bank c.mdl := by
  funext b; change List.map id _=_; rw [List.map_id_fun]; rfl
private theorem eq_project (c : Source) : project eqLayout (bank c)=TernarySameTM2.bank (FullFieldMachine.sameView c) := by
  funext b; cases b <;> (change List.map id _=_; rw [List.map_id_fun]; rfl)
private theorem dif_project (c : Source) : project difLayout (bank c)=TernaryDifferenceTM2.bank c.dif := by
  funext b; change List.map id _=_; rw [List.map_id_fun]; rfl
-- The source SquareView uses the actual modulus and difference-output owners.
-- The remaining projector/frame algebra is established with SquareOuter
-- physical bank-update lemmas after its exact child module freezes.

private theorem mod_target_ne : SquareOuterTM2.modulus≠SquareOuterTM2.target := by decide
private theorem sq_project (c : Source) :
    project sqLayout (bank c)=SquareOuterTM2.bank (FullFieldMachine.squareView c) := by
  funext b
  rw [FullFieldMachine.squareView,SquareOuterTM2.set_target_bank,SquareOuterTM2.set_modulus_bank]
  by_cases hm : b=SquareOuterTM2.modulus
  · subst b
    change List.map id (CountedModulusTM2.bank c.mdl CountedModulusTM2.candidateBank)=_
    rw [List.map_id_fun,CountedModulusTM2.candidate_view,Function.update_of_ne mod_target_ne,Function.update_self]
    rfl
  · by_cases ht : b=SquareOuterTM2.target
    · subst b
      change List.map id c.dif.output=_
      rw [List.map_id_fun,Function.update_self]
      rfl
    · rw [Function.update_of_ne ht,Function.update_of_ne hm]
      have he : sqHome b=⟨Bank.sq b,Equiv.refl _⟩ := by simp [sqHome,hm,ht]
      change List.map (⇑(sqHome b).2.symm) (bank c (sqHome b).1)=_
      rw [he]
      change List.map id (sqBank c.sq b)=_
      rw [List.map_id_fun]
      simp [sqBank,hm,ht]

theorem step_refines (c : Source) (r : Register) (hd : c.phase≠.done) :
    ∃ z, TM2.step machine (active c r)=some (active (FullFieldMachine.step c) z) := by
  rcases c with ⟨p,x,y,m,e,d,s,o⟩
  cases p with
  | modulus =>
    let c : Source := ⟨.modulus,x,y,m,e,d,s,o⟩
    by_cases h : m.phase=.done
    · refine ⟨boolMarker m.out.head?,?_⟩
      cases hOut : m.out with
      | nil =>
        simp [active,FullFieldMachine.control,FullFieldMachine.step,machine,phaseTag,CountedModulusMachine.control,
          TM2.step,TM2.stepAux,boolMarker,bank,CountedModulusTM2.bank,h,hOut]
        rfl
      | cons b bs =>
        cases b <;> simp [active,FullFieldMachine.control,FullFieldMachine.step,machine,phaseTag,CountedModulusMachine.control,
          TM2.step,TM2.stepAux,boolMarker,bank,CountedModulusTM2.bank,h,hOut]
        all_goals rfl
    · obtain ⟨z,hz⟩ := CountedModulusTM2.step_refines m r
      let t := {c with mdl:=CountedModulusMachine.step m}
      have he : FullFieldMachine.step c=t := by simp [c,t,FullFieldMachine.step,h]
      refine ⟨z,?_⟩
      change TM2.step machine (active c r)=some (active (FullFieldMachine.step c) z)
      rw [he]
      apply embed_step mdlLayout (mdlTag (control c)) (fun _=>control c) CountedModulusTM2.machine machine
        (CountedModulusMachine.control m) (CountedModulusMachine.control (CountedModulusMachine.step m)) r z (bank c) (bank t)
      · simp [c,mdlTag,FullFieldMachine.control,CountedModulusMachine.control,machine,h]
      · rw [mdl_project,mdl_project]; exact hz
      · intro j hj
        cases j with
        | mdl b => exact False.elim (hj b rfl)
        | _ => rfl
  | same =>
    let c : Source := ⟨.same,x,y,m,e,d,s,o⟩
    by_cases h : e.pc=.done
    · refine ⟨boolMarker e.out.head?,?_⟩
      cases hOut : e.out with
      | nil =>
        simp [active,FullFieldMachine.control,FullFieldMachine.step,machine,phaseTag,
          TM2.step,TM2.stepAux,boolMarker,bank,eqBank,TernarySameTM2.bank,h,hOut]
        rfl
      | cons b bs =>
        cases b <;> simp [active,FullFieldMachine.control,FullFieldMachine.step,machine,phaseTag,
          TM2.step,TM2.stepAux,boolMarker,bank,eqBank,TernarySameTM2.bank,h,hOut]
        all_goals rfl
    · let u := FullFieldMachine.sameView c
      let w := TernarySameMachine.step u
      let t := FullFieldMachine.sameWrite c w
      obtain ⟨z,hz⟩ := TernarySameTM2.step_refines u r
      have he : FullFieldMachine.step c=t := by simp [c,t,u,w,FullFieldMachine.step,h]
      refine ⟨z,?_⟩
      change TM2.step machine (active c r)=some (active (FullFieldMachine.step c) z)
      rw [he]
      apply embed_step eqLayout (eqTag (control c)) (fun _=>control c) TernarySameTM2.machine machine
        u.pc w.pc r z (bank c) (bank t)
      · simp [c,u,eqTag,FullFieldMachine.control,FullFieldMachine.sameView,machine,h]
      · rw [eq_project,eq_project,FullFieldMachine.same_alias]; exact hz
      · intro j hj
        cases j with
        | dif b => cases b <;> first | rfl | exact False.elim (hj .left rfl) | exact False.elim (hj .right rfl)
        | eq b => cases b with
          | left | right => rfl
          | saveL => exact False.elim (hj .saveL rfl)
          | saveR => exact False.elim (hj .saveR rfl)
          | out => exact False.elim (hj .out rfl)
        | mdl _ | sq _ | out => rfl
  | difference =>
    let c : Source := ⟨.difference,x,y,m,e,d,s,o⟩
    by_cases h : d.pc=.done
    · refine ⟨r,?_⟩
      simp [active,FullFieldMachine.control,FullFieldMachine.step,machine,phaseTag,jump,TM2.step,TM2.stepAux,h]
      rfl
    · obtain ⟨z,hz⟩ := TernaryDifferenceTM2.step_refines d r
      let t := {c with dif:=TernaryDifferenceMachine.step d}
      have he : FullFieldMachine.step c=t := by simp [c,t,FullFieldMachine.step,h]
      refine ⟨z,?_⟩
      change TM2.step machine (active c r)=some (active (FullFieldMachine.step c) z)
      rw [he]
      apply embed_step difLayout (difTag (control c)) (fun _=>control c) TernaryDifferenceTM2.machine machine
        d.pc (TernaryDifferenceMachine.step d).pc r z (bank c) (bank t)
      · simp [c,difTag,FullFieldMachine.control,machine,h]
      · rw [dif_project,dif_project]; exact hz
      · intro j hj; cases j with | dif b => exact False.elim (hj b rfl) | _ => rfl
  | square =>
    let c : Source := ⟨.square,x,y,m,e,d,s,o⟩
    by_cases h : s.phase=.done
    · refine ⟨boolMarker s.out.head?,?_⟩
      cases hOut : s.out with
      | nil =>
        simp [active,FullFieldMachine.control,FullFieldMachine.step,machine,phaseTag,SquareOuterMachine.control,
          TM2.step,TM2.stepAux,boolMarker,bank,sqBank,SquareOuterTM2.bank,h,hOut]
        rfl
      | cons b bs =>
        cases b <;> simp [active,FullFieldMachine.control,FullFieldMachine.step,machine,phaseTag,SquareOuterMachine.control,
          TM2.step,TM2.stepAux,boolMarker,bank,sqBank,SquareOuterTM2.bank,h,hOut]
        all_goals rfl
    · let u := FullFieldMachine.squareView c
      let w := SquareOuterMachine.step u
      let t := FullFieldMachine.squareWrite c w
      obtain ⟨z,hz⟩ := SquareOuterTM2.step_refines u r
      have he : FullFieldMachine.step c=t := by simp [c,t,u,w,FullFieldMachine.step,h]
      refine ⟨z,?_⟩
      change TM2.step machine (active c r)=some (active (FullFieldMachine.step c) z)
      rw [he]
      apply embed_step sqLayout (sqTag (control c)) (fun _=>control c) SquareOuterTM2.machine machine
        (SquareOuterMachine.control u) (SquareOuterMachine.control w) r z (bank c) (bank t)
      · have hu : SquareOuterMachine.control u=SquareOuterMachine.control s := rfl
        rw [hu]
        simp [c,sqTag,FullFieldMachine.control,SquareOuterMachine.control,machine,h]
      · rw [sq_project,sq_project,FullFieldMachine.square_alias]; exact hz
      · intro j hj
        cases j with
        | mdl b =>
          have hne : b≠CountedModulusTM2.candidateBank := fun h=>hj SquareOuterTM2.modulus (by rw [h]; simp [sqLayout,sqSlot,sqHome])
          change CountedModulusTM2.bank (CountedModulusMachine.setCandidate m (SquareOuterMachine.modulus w)) b=CountedModulusTM2.bank m b
          rw [CountedModulusTM2.set_candidate_bank,Function.update_of_ne hne]
        | dif b => cases b <;> first | rfl | exact False.elim (hj SquareOuterTM2.target (by simp [sqLayout,sqSlot,sqHome,Ne.symm mod_target_ne]))
        | sq b =>
          by_cases hb : b=SquareOuterTM2.modulus ∨ b=SquareOuterTM2.target
          · simp [bank,sqBank,hb]
          · have hm : b≠SquareOuterTM2.modulus := fun h=>hb (.inl h)
            have ht : b≠SquareOuterTM2.target := fun h=>hb (.inr h)
            exact False.elim (hj b (by simp [sqLayout,sqSlot,sqHome,hm,ht]))
        | eq _ | out => rfl
  | emit b =>
    refine ⟨r,?_⟩
    simp only [active,FullFieldMachine.control,FullFieldMachine.step,machine,jump,phaseTag,TM2.step,TM2.stepAux,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  | done => exact False.elim (hd rfl)
  | invalid => exact ⟨r,rfl⟩

theorem source_still (c : Source) (h : c.phase=.done) (n : ℕ) :
    FullFieldMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [FullFieldMachine.run,FullFieldMachine.step,h] using ih

theorem exact_to_done (n : ℕ) (c : Source) (v : Register)
    (h : (FullFieldMachine.run n c).phase=.done) :
    ∃ k≤n, ∃ z, Ticks (TM2.step machine) k (active c v) (active (FullFieldMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨0,le_rfl,v,.nil _⟩
  | succ n ih =>
    by_cases hd : c.phase=.done
    · exact ⟨0,Nat.zero_le _,v,by rw [source_still c hd]; exact .nil _⟩
    · obtain ⟨z,hz⟩ := step_refines c v hd
      obtain ⟨k,hk,u,ht⟩ := ih (FullFieldMachine.step c) z h
      exact ⟨k+1,by omega,u,.cons hz ht⟩

theorem encoded_fullField (a : ℕ) (x y : Option (Word a)) (v : Register) :
    let xs := x.map TernaryIterator.encode
    let ys := y.map TernaryIterator.encode
    ∃ k≤FullFieldMachine.fieldPrice a, ∃ z : Register, ∃ c : Source,
      Ticks (TM2.step machine) k (input (List.replicate a ()) xs ys v) (active c z) ∧
      FullFieldMachine.answered c (Gates.fullField a x y).1 (xs.getD []) (ys.getD []) := by
  obtain ⟨n,hn,h⟩ := FullFieldMachine.fullField_input a x y
  let c := FullFieldMachine.start (List.replicate a ()) (x.map TernaryIterator.encode) (y.map TernaryIterator.encode)
  obtain ⟨k,hk,z,ht⟩ := exact_to_done n c v h.1
  exact ⟨k,hk.trans hn,z,FullFieldMachine.run n c,ht,h⟩

end Patience.Orders.FieldSearch.FullFieldTM2
