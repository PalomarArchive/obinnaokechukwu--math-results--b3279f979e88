module
public import Patience.OrdersRecipeGridAddressMachine
public import Patience.OrdersRecipeLengthTM2

/-! # Actual high-bit insertion/removal scans used by grid division. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGridTransferTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | original | temp deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipeLengthTM2.Register
abbrev Phase := TensorRemainderMachine.Phase × Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
def owned (x t : List Bool) : Bank → List Bool | .original => x | .temp => t
def cfg (m : Bool) (p : TensorRemainderMachine.Phase) (r : Register) (x t : List Bool) : Cfg :=
  ⟨some (p,m),r,owned x t⟩

def machine : Phase → Stmt
  | (.read,m) => .pop .original (fun _ x => x) (.goto (fun | none => (.trim,m) | some b => (.save b,m)))
  | (.save b,m) => .push .temp (fun _ => b) (.goto (fun _ => (.read,m)))
  | (.trim,true) => .push .original (fun _ => false) (.goto (fun _ => (.restore,true)))
  | (.trim,false) => .pop .temp (fun _ x => x) (.goto (fun | some false => (.restore,false) | _ => (.invalid,false)))
  | (.restore,m) => .pop .temp (fun _ x => x) (.goto (fun | none => (.done,m) | some b => (.put b,m)))
  | (.put b,m) => .push .original (fun _ => b) (.goto (fun _ => (.restore,m)))
  | (.done,_) | (.invalid,_) => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  rcases p with ⟨p,b⟩; cases p <;> cases b <;> first | exact le_rfl | exact Nat.zero_le _

theorem scan (m : Bool) (x t : List Bool) (v : Register) :
    Ticks (TM2.step machine) (2*x.length+1) (cfg m .read v x t) (cfg m .trim none [] (x.reverse++t)) := by
  induction x generalizing t v with
  | nil =>
    apply ticks_one
    simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq,List.reverse_nil,List.nil_append]
    congr 1; funext j; cases j <;> rfl
  | cons b x ih =>
    have e : TM2.step machine (cfg m .read v (b::x) t)=some (cfg m (.save b) (some b) x t) := by
      simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq]
      congr 1; funext j; cases j <;> rfl
    have e' : TM2.step machine (cfg m (.save b) (some b) x t)=some (cfg m .read (some b) x (b::t)) := by
      simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq]
      congr 1; funext j; cases j <;> rfl
    have h := ih (b::t) (some b)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1=2*x.length+1+1+1 by omega]
    exact .cons e (.cons e' h)

theorem restore (m : Bool) (x t : List Bool) (v : Register) :
    Ticks (TM2.step machine) (2*t.length+1) (cfg m .restore v x t) (cfg m .done none (t.reverse++x) []) := by
  induction t generalizing x v with
  | nil =>
    apply ticks_one
    simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq,List.reverse_nil,List.nil_append]
    congr 1; funext j; cases j <;> rfl
  | cons b t ih =>
    have e : TM2.step machine (cfg m .restore v x (b::t))=some (cfg m (.put b) (some b) x t) := by
      simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq]
      congr 1; funext j; cases j <;> rfl
    have e' : TM2.step machine (cfg m (.put b) (some b) x t)=some (cfg m .restore (some b) (b::x) t) := by
      simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq]
      congr 1; funext j; cases j <;> rfl
    have h := ih (b::x) (some b)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(t.length+1)+1=2*t.length+1+1+1 by omega]
    exact .cons e (.cons e' h)

theorem encoded_widen {w d : ℕ} (hd : d<2^w) (v : Register) :
    Ticks (TM2.step machine) (4*w+4) (cfg true .read v (bits w d) [])
      ⟨none,none,owned (bits (w+1) d) []⟩ := by
  let x := bits w d
  have e := scan true x [] v
  rw [List.append_nil] at e
  have e' : TM2.step machine (cfg true .trim none [] x.reverse)=some (cfg true .restore none [false] x.reverse) := by
    simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq]
    congr 1; funext j; cases j <;> rfl
  have f := restore true [false] x.reverse none
  rw [List.reverse_reverse,List.length_reverse,show x.length=w from bits_length ..] at f
  rw [show x.length=w from bits_length ..] at e
  rw [TensorRemainderMachine.bits_high_zero hd]
  have h := ticks_join (ticks_join (ticks_join e (ticks_one e')) f) (ticks_one (show TM2.step machine (cfg true .done none (x++[false]) [])=some ⟨none,none,owned (x++[false]) []⟩ from rfl))
  simpa only [show 2*w+1+1+(2*w+1)+1=4*w+4 by omega] using h

theorem encoded_trim {w d : ℕ} (hd : d<2^w) (v : Register) :
    Ticks (TM2.step machine) (4*w+6) (cfg false .read v (bits (w+1) d) [])
      ⟨none,none,owned (bits w d) []⟩ := by
  let x := bits w d
  have e := scan false (bits (w+1) d) [] v
  rw [List.append_nil,bits_length,TensorRemainderMachine.bits_high_zero hd,List.reverse_append] at e
  have e' : TM2.step machine (cfg false .trim none [] (false::x.reverse))=some (cfg false .restore (some false) [] x.reverse) := by
    simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq]
    congr 1; funext j; cases j <;> rfl
  have f := restore false [] x.reverse (some false)
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,show x.length=w from bits_length ..] at f
  rw [TensorRemainderMachine.bits_high_zero hd]
  have h := ticks_join (ticks_join (ticks_join e (ticks_one e')) f) (ticks_one (show TM2.step machine (cfg false .done none x [])=some ⟨none,none,owned x []⟩ from rfl))
  simpa only [show 2*(w+1)+1+1+(2*w+1)+1=4*w+6 by omega] using h

end Patience.Orders.Query.RecipeGridTransferTM2
