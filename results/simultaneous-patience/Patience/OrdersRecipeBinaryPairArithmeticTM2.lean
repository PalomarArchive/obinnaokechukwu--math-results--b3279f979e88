module
public import Patience.OrdersRecipeBinaryPairArithmetic
public import Patience.OrdersSpanPacketTM2
public import Patience.OrdersSpanWordTransformTM2
public import Patience.OrdersAdditionTM2
public import Patience.OrdersStackLinker

/-! # Standard source pair arithmetic, preserving both operand owners.
The interleaved packet, conditional flag, trial word and mask are actual
stack data. The flag is popped into finite control before the mask scan. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeBinaryPairArithmeticTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | left | right | saveL | saveR | rev | packet | trial | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipeLengthTM2.Register
abbrev Stacks := Bank → List Bool
abbrev Mode := RecipeBinaryPairArithmetic.Mode

inductive Phase
  | packet (m : Mode) (p : SpanPacketTM2.Phase)
  | add (p : AdditionTM2.Phase)
  | sub (p : ConditionalTM2.Phase)
  | flag
  | mask (p : SpanWordTransformTM2.Phase)
  | done | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def packetSlot : SpanPacketTM2.Bank → Bank
  | .left => .left | .right => .right | .saveL => .saveL | .saveR => .saveR | .reversed => .rev | .packet => .packet
def addSlot : AdditionTM2.Bank → Bank
  | .input => .packet | .acc => .rev | .output => .out
def subSlot : ConditionalTM2.Bank → Bank
  | .input => .packet | .original => .saveL | .difference => .saveR | .output => .trial
def maskSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .trial | .save => .saveL | .rev => .rev | .out => .out

def packetLayout : Layout SpanPacketTM2.Alphabet Alphabet :=
  ⟨⟨packetSlot,by intro a b h;cases a <;> cases b <;> simp_all [packetSlot]⟩,fun _ => Equiv.refl Bool⟩
def addLayout : Layout AdditionTM2.Alphabet Alphabet :=
  ⟨⟨addSlot,by intro a b h;cases a <;> cases b <;> simp_all [addSlot]⟩,fun _ => Equiv.refl Bool⟩
def subLayout : Layout ConditionalTM2.Alphabet Alphabet :=
  ⟨⟨subSlot,by intro a b h;cases a <;> cases b <;> simp_all [subSlot]⟩,fun _ => Equiv.refl Bool⟩
def maskLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨maskSlot,by intro a b h;cases a <;> cases b <;> simp_all [maskSlot]⟩,fun _ => Equiv.refl Bool⟩

def next : Mode → Phase
  | .plus => .add (.read true) | .minus => .sub (.left false)
def machine : Phase → Stmt
  | .packet m p => relocate packetLayout (Phase.packet m) (fun _ => next m) (SpanPacketTM2.machine p)
  | .add p => relocate addLayout Phase.add (fun _ => .done) (AdditionTM2.machine p)
  | .sub p => relocate subLayout Phase.sub (fun _ => .flag) (ConditionalTM2.machine p)
  | .flag => .pop .trial (fun _ x => x) (.goto (fun | none => .invalid | some b => .mask (.take (.mask b))))
  | .mask p => relocate maskLayout Phase.mask (fun _ => .done) (SpanWordTransformTM2.machine p)
  | .done | .invalid => .halt

def owned (x y p t o : List Bool) : Stacks
  | .left => x | .right => y | .packet => p | .trial => t | .out => o | _ => []

def start (m : Mode) (x y : List Bool) (v : Register) : Cfg :=
  ⟨some (.packet m (.left,false)),v,owned x y [] [] []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | packet m p => rw [machine,relocate_calls]; exact SpanPacketTM2.stack_calls p
  | add p => rw [machine,relocate_calls]; exact AdditionTM2.stack_calls p
  | sub p => rw [machine,relocate_calls]; cases p <;> first | exact le_rfl | exact Nat.zero_le _
  | mask p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | flag => exact le_rfl
  | _ => exact Nat.zero_le _

private theorem view {K : Type} (e : Layout (fun _ : K => Bool) Alphabet)
    (he : ∀ k, e.symbols k=Equiv.refl Bool) (s : Stacks) (k : K) :
    project e s k=s (e.slot k) := by simp [project,he]

private theorem framed {K : Type} (e : Layout (fun _ : K => Bool) Alphabet)
    (he : ∀ k, e.symbols k=Equiv.refl Bool) {s target : Stacks} {a : K → List Bool}
    (hp : project e s=a) (hv : ∀ k, a k=target (e.slot k))
    (hf : ∀ j, (∀ k, j≠e.slot k)→ s j=target j) : s=target := by
  funext j
  by_cases h : ∃ k, j=e.slot k
  · obtain ⟨k,rfl⟩ := h
    have h' := congrFun hp k
    rw [view e he] at h'
    exact h'.trans (hv k)
  · exact hf j (fun k eq => h ⟨k,eq⟩)

theorem packet_execution (m : Mode) (x y : List Bool) (he : x.length=y.length) (v : Register) :
    ∃ k≤14*x.length+6, ∃ z,
    Ticks (TM2.step machine) k (start m x y v)
      ⟨some (next m),z,owned x y (ConditionalMachine.interleave x y) [] []⟩ := by
  obtain ⟨k,hk,z,h⟩ := SpanPacketTM2.encoded_packet false x y he v
  simp only [Bool.false_eq_true,ite_false,List.replicate_zero,List.append_nil,SpanPacketMachine.price] at hk h
  obtain ⟨s,hs,hp,hf⟩ := halt_to_next packetLayout (Phase.packet m) (fun _ => next m)
    SpanPacketTM2.machine machine (fun _ => rfl) h (b := start m x y v) (by
      refine ⟨rfl,rfl,?_⟩
      funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  have e : s=owned x y (ConditionalMachine.interleave x y) [] [] := by
    apply framed packetLayout (fun _ => rfl) hp
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf j hj]; cases j <;> first | rfl | exact False.elim (hj .packet rfl)
  rw [e] at hs
  exact ⟨k,hk,z,hs⟩

theorem encoded_plus {w x y : ℕ} (h : x+y<2^w) (v : Register) :
    ∃ k≤19*w+10, ∃ z, Ticks (TM2.step machine) k (start .plus (bits w x) (bits w y) v)
      ⟨none,z,owned (bits w x) (bits w y) [] [] (bits w (x+y))⟩ := by
  let a := bits w x
  let b := bits w y
  let p := ConditionalMachine.interleave a b
  obtain ⟨k,hk,z,ht⟩ := packet_execution .plus a b (by simp [a,b,bits_length]) v
  have e := (AdditionMachine.io_correct w x y h).2
  have hp : AdditionTM2.terminal (AdditionMachine.run (5*w+2) (AdditionMachine.start p)).pc=true := by rw [e]; rfl
  obtain ⟨l,hl,z',h'⟩ := AdditionTM2.actual_execution _ (AdditionMachine.start p) z hp
  rw [e] at h'
  obtain ⟨s,hs,hp',hf⟩ := halt_to_next addLayout Phase.add (fun _ => Phase.done)
    AdditionTM2.machine machine (fun _ => rfl) h'
    (b := ⟨some (next .plus),z,owned a b p [] []⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  have es : s=owned a b [] [] (bits w (x+y)) := by
    apply framed addLayout (fun _ => rfl) hp'
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf j hj]; cases j <;> first | rfl | exact False.elim (hj .input rfl) | exact False.elim (hj .output rfl)
  rw [es] at hs
  simp [a,bits_length] at hk
  exact ⟨k+l+1,by omega,z',ticks_join (ticks_join ht hs) (ticks_one rfl)⟩

theorem encoded_minus {w x y : ℕ} (hx : x<2^w) (hy : y<2^w) (v : Register) :
    ∃ k≤28*w+16, ∃ z, Ticks (TM2.step machine) k (start .minus (bits w x) (bits w y) v)
      ⟨none,z,owned (bits w x) (bits w y) [] (bits w (if x<y then x else x-y)) (bits w (x-y))⟩ := by
  let a := bits w x
  let b := bits w y
  let p := ConditionalMachine.interleave a b
  let trial := bits w (if x<y then x else x-y)
  let ok := decide (y≤x)
  obtain ⟨k,hk,z,ht⟩ := packet_execution .minus a b (by simp [a,b,bits_length]) v
  have e := (ConditionalMachine.io_correct w x y hx hy).2
  have hp : ConditionalTM2.terminal (ConditionalMachine.run (7*w+3) (ConditionalMachine.start p)).pc=true := by rw [e]; rfl
  obtain ⟨l,hl,z',h'⟩ := ConditionalTM2.actual_execution _ (ConditionalMachine.start p) z hp
  rw [e] at h'
  obtain ⟨s,hs,hp',hf⟩ := halt_to_next subLayout Phase.sub (fun _ => Phase.flag)
    ConditionalTM2.machine machine (fun _ => rfl) h'
    (b := ⟨some (next .minus),z,owned a b p [] []⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  have es : s=owned a b [] (ok::trial) [] := by
    apply framed subLayout (fun _ => rfl) hp'
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf j hj]; cases j <;> first | rfl | exact False.elim (hj .input rfl) | exact False.elim (hj .output rfl)
  rw [es] at hs
  have ef : TM2.step machine ⟨some .flag,z',owned a b [] (ok::trial) []⟩=
      some ⟨some (.mask (.take (.mask ok))),some ok,owned a b [] trial []⟩ := by
    simp only [machine,TM2.step,TM2.stepAux,Option.some.injEq]
    congr 1; funext j; cases j <;> rfl
  have hword : SpanWordTransformMachine.word (.mask ok) trial=bits w (x-y) := by
    by_cases h : y≤x
    · simp [ok,h,trial,SpanWordTransformMachine.word_mask_true,show ¬(x<y) by omega]
    · simp [ok,h,trial,SpanWordTransformMachine.word_mask_false,bits_length,←DivisionMachine.bits_zero,
        Nat.sub_eq_zero_of_le (by omega : x≤y)]
  obtain ⟨j,hj,z'',hmask⟩ := SpanWordTransformTM2.encoded_transform (.mask ok) trial (some ok)
  rw [hword] at hmask
  obtain ⟨t,ht',hp'',hf'⟩ := halt_to_next maskLayout Phase.mask (fun _ => Phase.done)
    SpanWordTransformTM2.machine machine (fun _ => rfl) hmask
    (b := ⟨some (.mask (.take (.mask ok))),some ok,owned a b [] trial []⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  have et : t=owned a b [] trial (bits w (x-y)) := by
    apply framed maskLayout (fun _ => rfl) hp''
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf' j hj]; cases j <;> first | rfl | exact False.elim (hj .out rfl)
  rw [et] at ht'
  simp [a,bits_length] at hk
  simp [trial,bits_length,SpanWordTransformMachine.price] at hj
  exact ⟨k+l+1+j+1,by omega,z'',ticks_join (ticks_join (ticks_join (ticks_join ht hs) (ticks_one ef)) ht') (ticks_one rfl)⟩

end Patience.Orders.Query.RecipeBinaryPairArithmeticTM2
