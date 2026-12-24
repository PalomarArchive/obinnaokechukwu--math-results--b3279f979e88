module
public import Patience.OrdersCapWidthTM2

/-! # Standard finite-control narrowing
All discarded high bits are popped; each retained bit is physically
reversed and restored. The unary low-width limit is consumed. -/
@[expose] public section
namespace Patience.Orders.Query.CapNarrowTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := CapNarrowMachine.Config
abbrev Phase := CapNarrowMachine.Phase
abbrev Register := CapWidthTM2.Register

abbrev Bank := CapWidthTM2.Bank
abbrev Alphabet := CapWidthTM2.Alphabet
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def machine : Phase → Stmt
  | .read => .pop .count (fun _ x => x.map (fun _ => true)) (.goto (fun | none => .discardHigh | some _ => .take))
  | .take => .pop .source (fun _ x => x) (.goto (fun
      | none => .invalid
      | some x => .save x))
  | .save x => .push .scratch (fun _ => x) (jump .read)
  | .discardHigh => .pop .source (fun _ x => x) (.goto (fun
      | none => .restore
      | some _ => .discardHigh))
  | .restore => .pop .scratch (fun _ x => x) (.goto (fun
      | none => .done
      | some x => .put x))
  | .put x => .push .output (fun _ => x) (jump .restore)
  | .done | .invalid => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .source => c.source
  | .scratch => c.scratch
  | .output => c.out
  | .count => c.limit

def active (c : Source) (r : Register) : Cfg := ⟨some c.pc,r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> decide +revert

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) : CapNarrowMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [CapNarrowMachine.run,CapNarrowMachine.step,h] using ih

theorem halting (c : Source) (r : Register) (h : c.pc=.done) :
    TM2.step machine (active c r)=some (halted c r) := by
  simp only [active,halted,TM2.step,h]
  rfl

theorem step_refines (c : Source) (r : Register) (h : c.pc≠.done) (hi : c.pc≠.invalid) :
    ∃ r', TM2.step machine (active c r)=some (active (CapNarrowMachine.step c) r') := by
  rcases c with ⟨p,n,i,s,o⟩
  cases p
  · refine ⟨n.head?.map (fun _ => true),?_⟩
    cases n <;> simp only [active,TM2.step,machine,TM2.stepAux,CapNarrowMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨i.head?,?_⟩
    cases i <;> simp only [active,TM2.step,machine,TM2.stepAux,CapNarrowMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,CapNarrowMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨i.head?,?_⟩
    cases i <;> simp only [active,TM2.step,machine,TM2.stepAux,CapNarrowMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨s.head?,?_⟩
    cases s <;> simp only [active,TM2.step,machine,TM2.stepAux,CapNarrowMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,CapNarrowMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · exact False.elim (h rfl)
  · exact False.elim (hi rfl)

theorem invalid_still {c : Source} (h : c.pc=.invalid) (n : ℕ) :
    CapNarrowMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [CapNarrowMachine.run,CapNarrowMachine.step,h] using ih

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (CapNarrowMachine.run n c).pc=.done) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v) (halted (CapNarrowMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · have e := source_still hc (n+1)
      rw [e]; exact ⟨1,by omega,v,ticks_one (halting c v hc)⟩
    · have hi : c.pc≠.invalid := by
        intro hc'
        rw [invalid_still hc' (n+1),hc'] at h
        contradiction
      obtain ⟨v',e⟩ := step_refines c v hc hi
      obtain ⟨k,hk,z,t⟩ := ih (CapNarrowMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem encoded_narrow (lo hi : List Bool) (v : Register) :
    ∃ n≤5*lo.length+hi.length+4, ∃ z,
      Ticks (TM2.step machine) n
        (active (CapNarrowMachine.start (List.replicate lo.length ()) (lo++hi)) v)
        (halted ⟨.done,[],[],[],lo⟩ z) := by
  have h := CapNarrowMachine.input lo hi
  have hd : (CapNarrowMachine.run (CapNarrowMachine.price lo.length hi.length)
      (CapNarrowMachine.start (List.replicate lo.length ()) (lo++hi))).pc=.done := by rw [h]
  obtain ⟨n,hn,z,ht⟩ := actual_execution _ _ v hd
  rw [h] at ht
  unfold CapNarrowMachine.price at hn
  exact ⟨n,by omega,z,ht⟩

theorem encoded_narrows {w a : ℕ} (h : a<2^w) (v : Register) :
    ∃ n≤6*w+5, ∃ z,
      Ticks (TM2.step machine) n
        (active (CapNarrowMachine.start (List.replicate w ()) (bits (sqrtWidth w) a)) v)
        (halted ⟨.done,[],[],[],bits w a⟩ z) := by
  have hs := CapNarrowMachine.narrows h
  have hd : (CapNarrowMachine.run (6*w+4)
      (CapNarrowMachine.start (List.replicate w ()) (bits (sqrtWidth w) a))).pc=.done := by rw [hs]
  obtain ⟨n,hn,z,ht⟩ := actual_execution _ _ v hd
  rw [hs] at ht
  exact ⟨n,hn,z,ht⟩

end Patience.Orders.Query.CapNarrowTM2
