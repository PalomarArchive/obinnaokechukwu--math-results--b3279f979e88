module
public import Patience.OrdersTensorStreamTM2
public import Patience.OrdersRadixFactorHeadInputsTM2
public import Patience.OrdersStackRegisterLinker

/-! # Parse one actual prepared record and perform both real shared-divisor
radix divisions. No factor bit is supplied at this stage. The terminal finite
tag and physical degree and quotient owners feed the true factor dispatcher. -/
@[expose] public section
namespace Patience.Orders.Query.PreparedHeadInputsTM2
open Turing Patience.Orders.Binary StackLinker StackRegisterLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Symbol := TensorStreamMachine.Symbol
abbrev Tag := FactorDispatchMachine.Tag
abbrev Register := Option Symbol × Option Bool
inductive Bank | source | degree | radix (b : RadixFactorHeadInputsTM2.Bank)
deriving DecidableEq, Repr, Fintype
def Alphabet : Bank → Type
  | .source => Symbol | .degree => Unit | .radix _ => Bool
inductive Phase | parse (p : TensorStreamTM2.Phase) | entry (tag : Tag)
  | radix (tag : Tag) (p : RadixFactorHeadInputsTM2.Phase) | exhausted | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def parseReg : RegisterView TensorStreamTM2.Register Register :=
  ⟨Prod.fst,fun v => (v,none),fun _ => rfl⟩
def radixReg : RegisterView RadixFactorHeadInputsTM2.Register Register :=
  ⟨Prod.snd,fun v => (none,v),fun _ => rfl⟩
def parseSlot : TensorStreamTM2.Bank → Bank
  | .source => .source | .degree => .degree | .divisor => .radix .divisor
def parseLayout : Layout TensorStreamTM2.Alphabet Alphabet :=
  ⟨⟨parseSlot,by intro a b h;cases a <;> cases b <;> simp_all [parseSlot]⟩,
    fun k => by cases k <;> rfl⟩
def radixLayout : Layout RadixFactorHeadInputsTM2.Alphabet Alphabet :=
  ⟨⟨Bank.radix,fun _ _ h => Bank.radix.inj h⟩,fun _ => Equiv.refl Bool⟩
def nextParse : Register → Phase
  | (some (.tag t),_) => .entry t | (none,_) => .exhausted | _ => .invalid
def machine : Phase → Stmt
  | .parse p => relocate parseLayout Phase.parse nextParse (liftStmt parseReg (TensorStreamTM2.machine p))
  | .entry t => .load (fun _ => radixReg.put none) (.goto (fun _ => .radix t (.reverseRaw true)))
  | .radix t p => relocate radixLayout (Phase.radix t) (fun _ => .invalid) (liftStmt radixReg (RadixFactorHeadInputsTM2.machine p))
  | .exhausted | .invalid => .halt

def owned (s : List Symbol) (d : List Unit) (r : RadixFactorHeadInputsTM2.Stacks) : (k : Bank) → List (Alphabet k)
  | .source => s | .degree => d | .radix b => r b
def start (s : List Symbol) (x y : List Bool) (v : TensorStreamTM2.Register) : Cfg :=
  ⟨some (.parse .readTag),parseReg.put v,owned s [] (RadixFactorHeadInputsTM2.start x y [] none).stk⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  cases p with
  | parse p => rw [machine,relocate_calls,lift_calls];exact TensorStreamTM2.stack_calls p
  | radix t p => rw [machine,relocate_calls,lift_calls];exact (RadixFactorHeadInputsTM2.stack_calls p).trans (by decide)
  | _ => exact Nat.zero_le _

theorem encoded_headInputs {w : ℕ} (f : Factor) (fs : List Factor) (hw : width (f::fs)<2^w)
    (i j : Fin (width (f::fs))) (v : TensorStreamTM2.Register) :
    let d := width fs
    let a : DivisionMachine.Config := ⟨.done,[],[],[],bits (w+1) (i.val%d),[],[],DivisionMachine.cleanInner⟩
    let b : DivisionMachine.Config := ⟨.done,[],[],[],bits (w+1) (j.val%d),[],[],DivisionMachine.cleanInner⟩
    ∃ k≤TensorStreamMachine.transferPrice w f+44*w^2+96*w+28,
      Ticks (TM2.step machine) k (start (TensorStreamMachine.prepared w (f::fs)) (bits w i.val) (bits w j.val) v)
      ⟨some (.radix (FactorDispatchMachine.tag f) .done),radixReg.put none,
        owned (TensorStreamMachine.prepared w fs) (FactorDispatchMachine.degree f)
          (RadixFactorHeadInputsTM2.owned [] [] (bits (w+1) d) a b [] (bits w (i.val/d)) (bits w (j.val/d)))⟩ := by
  intro d a b
  let I := bits w i.val
  let J := bits w j.val
  let D := bits (w+1) d
  let src := TensorStreamMachine.prepared w (f::fs)
  let tail := TensorStreamMachine.prepared w fs
  let deg := FactorDispatchMachine.degree f
  let tag := FactorDispatchMachine.tag f
  let startRadix := (RadixFactorHeadInputsTM2.start I J D none).stk
  have hi : i.val<2^w := i.isLt.trans hw
  have hj : j.val<2^w := j.isLt.trans hw
  have hd0 : 0<d := width_pos fs
  have hd : d<2^w := by
    have hsz : 0<size f := size_pos f
    exact (Nat.le_mul_of_pos_left d hsz).trans_lt hw
  obtain ⟨k,hk,e⟩ := TensorStreamTM2.encoded_record w f fs v
  have e' := lift_run parseReg TensorStreamTM2.machine e
  obtain ⟨s,g,hp,hf⟩ := halt_to_next parseLayout Phase.parse nextParse
    (liftStmt parseReg ∘ TensorStreamTM2.machine) machine (fun _ => rfl) e' (b := start src I J v) (by
      refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> first | rfl | (change List.map id src=src;rw [List.map_id_fun];rfl))
  have es : s=owned tail deg startRadix := by
    funext j
    cases j with
    | source =>
      have h := congrFun hp TensorStreamTM2.Bank.source
      change List.map id (s .source)=tail at h
      rwa [List.map_id_fun] at h
    | degree =>
      have h := congrFun hp TensorStreamTM2.Bank.degree
      change List.map id (s .degree)=deg at h
      rwa [List.map_id_fun] at h
    | radix j =>
      cases j
      case divisor =>
        have h := congrFun hp TensorStreamTM2.Bank.divisor
        change List.map id (s (.radix .divisor))=D at h
        rwa [List.map_id_fun] at h
      case raw side => cases side <;> exact hf (.radix (.raw _)) (by intro j;cases j <;> simp [parseLayout,parseSlot])
      case div side b => cases side <;> cases b <;> exact hf (.radix (.div _ _)) (by intro j;cases j <;> simp [parseLayout,parseSlot])
      case work => exact hf (.radix .work) (by intro j;cases j <;> simp [parseLayout,parseSlot])
      case payload side => cases side <;> exact hf (.radix (.payload _)) (by intro j;cases j <;> simp [parseLayout,parseSlot])
  rw [es] at g
  have g' : TM2.step machine ⟨some (.entry tag),parseReg.put (some (.tag tag)),owned tail deg startRadix⟩ =
      some ⟨some (.radix tag (.reverseRaw true)),radixReg.put none,owned tail deg startRadix⟩ := rfl
  obtain ⟨l,hl,h⟩ := RadixFactorHeadInputsTM2.encoded_inputs hi hj hd hd0 none
  have h' := lift_run radixReg RadixFactorHeadInputsTM2.machine h
  obtain ⟨⟨p,z,t⟩,q,hp',hf'⟩ := relocate_run radixLayout (Phase.radix tag) (fun _ => .invalid)
    (liftStmt radixReg ∘ RadixFactorHeadInputsTM2.machine) machine (fun _ => rfl) h'
    (b := ⟨some (.radix tag (.reverseRaw true)),radixReg.put none,owned tail deg startRadix⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext j;change List.map id (startRadix j)=_;rw [List.map_id_fun];rfl)
  obtain ⟨hp1,hz,hps⟩ := hp'
  change p=some (.radix tag .done) at hp1
  change z=radixReg.put none at hz
  subst p
  subst z
  have et : t=owned tail deg (RadixFactorHeadInputsTM2.owned [] [] D a b [] (bits w (i.val/d)) (bits w (j.val/d))) := by
    funext j
    cases j with
    | source => exact hf' .source (by intro j;exact Bank.noConfusion)
    | degree => exact hf' .degree (by intro j;exact Bank.noConfusion)
    | radix j =>
      have h := congrFun hps j
      change List.map id (t (.radix j))=_ at h
      rwa [List.map_id_fun] at h
  rw [et] at q
  exact ⟨k+1+l,by omega,ticks_join (ticks_join g (ticks_one g')) q⟩

theorem empty_stream (x y : List Bool) (v : TensorStreamTM2.Register) :
    Ticks (TM2.step machine) 2 (start [] x y v)
      ⟨some .exhausted,parseReg.put none,owned [] [] (RadixFactorHeadInputsTM2.start x y [] none).stk⟩ := by
  apply Ticks.cons (b := ⟨some (.parse .exhausted),parseReg.put none,owned [] [] (RadixFactorHeadInputsTM2.start x y [] none).stk⟩)
  · rfl
  · exact ticks_one rfl

noncomputable section
local instance : Fintype Tag := Fintype.ofFinite _
local instance : Fintype TensorStreamTM2.Phase := Fintype.ofFinite _
local instance : Fintype RadixFactorHeadInputsTM2.Phase := Fintype.ofFinite _
deriving instance Fintype for Phase
end

end Patience.Orders.Query.PreparedHeadInputsTM2
