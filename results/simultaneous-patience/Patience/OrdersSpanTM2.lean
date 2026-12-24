module
public import Patience.OrdersSpanMachine
public import Patience.OrdersSpanPacketTM2
public import Patience.OrdersConditionalTM2
public import Patience.OrdersSpanWordTransformTM2
public import Patience.OrdersAdditionTM2
public import Patience.OrdersPreservedCompareTM2
public import Patience.OrdersStackLinker

/-! Standard TM2 lowering of the complete physical saturating span.
All phase handoffs reuse the existing owners in injective bank layouts. -/
@[expose] public section
namespace Patience.Orders.Query.SpanTM2
open Turing Function Patience.Orders.Binary
open StackLinker ConditionalTM2 CountedStackCompiler

abbrev P := SpanPacketTM2.Phase
abbrev C := ConditionalTM2.Phase
abbrev W := SpanWordTransformTM2.Phase
abbrev A := AdditionTM2.Phase
abbrev K := PreservedCompareTM2.Phase
abbrev Register := ConditionalTM2.Register

inductive Bank
  | size | rank | trial | difference | one | span | cutoff | packet
  | savedL | savedR | reversed | original | subDifference | acc
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool

inductive Phase
  | packet0 (p : P) | subtract (p : C) | popFlag
  | mask (p : W) | literal1 (p : W) | packet1 (p : P)
  | add (p : A) | literal23 (p : W) | compare (p : K) | done (large : Bool)

instance : Finite Phase := by
  let f : Phase → P ⊕ (C ⊕ (Unit ⊕ (W ⊕ (W ⊕ (P ⊕ (A ⊕ (W ⊕ (K ⊕ Bool))))))))
    | .packet0 p => .inl p
    | .subtract p => .inr (.inl p)
    | .popFlag => .inr (.inr (.inl ()))
    | .mask p => .inr (.inr (.inr (.inl p)))
    | .literal1 p => .inr (.inr (.inr (.inr (.inl p))))
    | .packet1 p => .inr (.inr (.inr (.inr (.inr (.inl p)))))
    | .add p => .inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))
    | .literal23 p => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))
    | .compare p => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))))
    | .done b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr b))))))))
  exact Finite.of_injective f (by intro x y h; cases x <;> cases y <;> simp_all [f])

instance : Inhabited Phase := ⟨.packet0 ⟨.left,true⟩⟩

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def packSlot (first : Bool) : SpanPacketTM2.Bank → Bank
  | .left => if first then .size else .difference
  | .right => if first then .rank else .one
  | .saveL => .savedL
  | .saveR => .savedR
  | .reversed => .reversed
  | .packet => .packet

def packLayout (first : Bool) : Layout SpanPacketTM2.Alphabet Alphabet :=
  ⟨⟨packSlot first,by intro x y h; cases first <;> cases x <;> cases y <;> simp_all [packSlot]⟩,
    fun _ => Equiv.refl Bool⟩

def subSlot : ConditionalTM2.Bank → Bank
  | .input => .packet
  | .original => .original
  | .difference => .subDifference
  | .output => .trial

def subLayout : Layout ConditionalTM2.Alphabet Alphabet :=
  ⟨⟨subSlot,by decide⟩,fun _ => Equiv.refl Bool⟩

inductive TransformKind | mask | one | cutoff
deriving DecidableEq, Fintype

def transformSlot (kind : TransformKind) : SpanWordTransformTM2.Bank → Bank
  | .src => match kind with
    | .mask => .trial | .one => .difference | .cutoff => .span
  | .save => .savedL
  | .rev => .reversed
  | .out => match kind with
    | .mask => .difference | .one => .one | .cutoff => .cutoff

def transformLayout (kind : TransformKind) : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨transformSlot kind,by cases kind <;> decide⟩,fun _ => Equiv.refl Bool⟩

def additionSlot : AdditionTM2.Bank → Bank
  | .input => .packet
  | .acc => .acc
  | .output => .span

def additionLayout : Layout AdditionTM2.Alphabet Alphabet :=
  ⟨⟨additionSlot,by decide⟩,fun _ => Equiv.refl Bool⟩

def compareSlot : PreservedCompareTM2.Bank → Bank
  | .left => .span
  | .right => .cutoff
  | .saveL => .savedL
  | .saveR => .savedR

def compareLayout : Layout PreservedCompareTM2.Alphabet Alphabet :=
  ⟨⟨compareSlot,by decide⟩,fun _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .packet0 p => relocate (packLayout true) Phase.packet0
      (fun _ => .subtract (.left false)) (SpanPacketTM2.machine p)
  | .subtract p => relocate subLayout Phase.subtract (fun _ => .popFlag) (ConditionalTM2.machine p)
  | .popFlag => .pop .trial (fun _ x => x) (.goto (fun b => .mask (.take (.mask (b.getD false)))))
  | .mask p => relocate (transformLayout .mask) Phase.mask
      (fun _ => .literal1 (.take (.literal 1))) (SpanWordTransformTM2.machine p)
  | .literal1 p => relocate (transformLayout .one) Phase.literal1
      (fun _ => .packet1 ⟨.left,false⟩) (SpanWordTransformTM2.machine p)
  | .packet1 p => relocate (packLayout false) Phase.packet1
      (fun _ => .add (.read true)) (SpanPacketTM2.machine p)
  | .add p => relocate additionLayout Phase.add
      (fun _ => .literal23 (.take (.literal 23))) (AdditionTM2.machine p)
  | .literal23 p => relocate (transformLayout .cutoff) Phase.literal23
      (fun _ => .compare (.left false)) (SpanWordTransformTM2.machine p)
  | .compare p => relocate compareLayout Phase.compare
      (fun b => .done (b.getD false)) (PreservedCompareTM2.machine p)
  | .done _ => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | packet0 p | packet1 p => simp only [machine,relocate_calls]; exact SpanPacketTM2.stack_calls p
  | subtract p => simp only [machine,relocate_calls]; cases p <;> first | exact le_rfl | exact Nat.zero_le _
  | mask p | literal1 p | literal23 p =>
    simp only [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | add p => simp only [machine,relocate_calls]; exact AdditionTM2.stack_calls p
  | compare p => simp only [machine,relocate_calls]; exact PreservedCompareTM2.stack_calls p
  | popFlag => decide
  | done _ => exact Nat.zero_le _


/-- All meaningful output data occupy separate physical Bit owners.
Scratch is empty only at completed stage boundaries. -/
structure Values where
  size : List Bool := []
  rank : List Bool := []
  trial : List Bool := []
  difference : List Bool := []
  one : List Bool := []
  span : List Bool := []
  cutoff : List Bool := []
  packet : List Bool := []

def owned (s : Values) : Stacks
  | .size => s.size | .rank => s.rank | .trial => s.trial
  | .difference => s.difference | .one => s.one | .span => s.span
  | .cutoff => s.cutoff | .packet => s.packet
  | _ => []

private theorem linked_exact {B L : Type} [DecidableEq B] {Γ : B → Type}
    (e : Layout Γ Alphabet) (tag : L → Phase) (finish : Register → Phase)
    (child : L → TM2.Stmt Γ L Register)
    (hCode : ∀ pc, machine (tag pc)=relocate e tag finish (child pc))
    {p : L} {v v' : Register} {s s' : Values} {n : ℕ}
    (h : Ticks (TM2.step child) n
      ⟨some p,v,project e (owned s)⟩ ⟨none,v',project e (owned s')⟩)
    (hf : ∀ j, (∀ k, j≠e.slot k) → owned s' j=owned s j) :
    Ticks (TM2.step machine) n ⟨some (tag p),v,owned s⟩
      ⟨some (finish v'),v',owned s'⟩ := by
  obtain ⟨t,ht,hProj,hFrame⟩ := halt_to_next e tag finish child machine hCode h
    (b := ⟨some (tag p),v,owned s⟩) ⟨rfl,rfl,rfl⟩
  have hS : t=owned s' := by
    funext j
    by_cases hmem : ∃ k, j=e.slot k
    · obtain ⟨k,rfl⟩ := hmem
      have hh := congrFun hProj k
      exact (List.map_injective_iff.mpr (e.symbols k).symm.injective) hh
    · have hne : ∀ k, j≠e.slot k := fun k hk => hmem ⟨k,hk⟩
      exact (hFrame _ hne).trans (hf _ hne).symm
  simpa only [hS] using ht

/-- The two genuine packet stages; both restore their source owners,
and only the already empty packet bank receives the interleaved word. -/
theorem pack_round (first : Bool) (v : Register) (s : Values)
    (hp : s.packet=[])
    (hL : (if first then s.size else s.difference).length=
      (if first then s.rank else s.one).length) :
    let x := if first then s.size else s.difference
    let y := if first then s.rank else s.one
    let zpad := List.replicate (if first then 5 else 0) false
    let t := {s with packet := ConditionalMachine.interleave (x++zpad) (y++zpad)}
    let tag := if first then Phase.packet0 else Phase.packet1
    let finish := if first then (fun _ : Register => Phase.subtract (.left false))
      else (fun _ => Phase.add (.read true))
    ∃ k≤SpanPacketMachine.price first x.length+1, ∃ r,
      Ticks (TM2.step machine) k ⟨some (tag ⟨.left,first⟩),v,owned s⟩
        ⟨some (finish r),r,owned t⟩ := by
  dsimp only
  obtain ⟨k,hk,r,h⟩ := SpanPacketTM2.encoded_packet first
    (if first then s.size else s.difference) (if first then s.rank else s.one) hL v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact (packLayout first) _ _ SpanPacketTM2.machine
  · intro p
    cases first <;> rfl
  · convert h using 1 <;> (congr 1; funext b; cases first <;> cases b <;> simp [project,packLayout,packSlot,owned,SpanPacketTM2.bank,SpanPacketMachine.start,hp])
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .packet (by cases first <;> rfl))


theorem subtract_round (v : Register) (s : Values) (w x y : ℕ)
    (hx : x<2^w) (hy : y<2^w)
    (hp : s.packet=ConditionalMachine.interleave (bits w x) (bits w y))
    (ht : s.trial=[]) :
    let out := decide (y≤x)::bits w (if x<y then x else x-y)
    ∃ k≤7*w+4, ∃ r, Ticks (TM2.step machine) k
      ⟨some (.subtract (.left false)),v,owned s⟩
      ⟨some .popFlag,r,owned {s with packet := [],trial := out}⟩ := by
  dsimp only
  let c := ConditionalMachine.start (ConditionalMachine.interleave (bits w x) (bits w y))
  have hRun := (ConditionalMachine.io_correct w x y hx hy).2
  have hTerm : ConditionalTM2.terminal (ConditionalMachine.run (7*w+3) c).pc=true := by
    rw [show ConditionalMachine.run (7*w+3) c=_ from hRun]; rfl
  obtain ⟨k,hk,r,h⟩ := ConditionalTM2.actual_execution (7*w+3) c v hTerm
  rw [show ConditionalMachine.run (7*w+3) c=_ from hRun] at h
  refine ⟨k,by omega,r,?_⟩
  apply linked_exact subLayout Phase.subtract (fun _ => .popFlag) ConditionalTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,subLayout,subSlot,owned,ConditionalTM2.bank,ConditionalMachine.start,c,hp,ht])
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .input rfl) | (exfalso; exact hj .output rfl)

/-- Pop the actual branch bit from the output word in a counted instruction. -/
theorem pop_round (v : Register) (s : Values) (b : Bool) (trial : List Bool)
    (ht : s.trial=b::trial) :
    Ticks (TM2.step machine) 1 ⟨some .popFlag,v,owned s⟩
      ⟨some (.mask (.take (.mask b))),some b,owned {s with trial := trial}⟩ := by
  apply ticks_one
  have hh : owned s Bank.trial=b::trial := ht
  simp only [TM2.step, machine, TM2.stepAux,hh,List.head?_cons,List.tail_cons,Option.getD_some]
  congr 2
  funext k
  cases k <;> simp [owned]

def transformTag : TransformKind → W → Phase
  | .mask => Phase.mask
  | .one => Phase.literal1
  | .cutoff => Phase.literal23

def transformNext : TransformKind → Register → Phase
  | .mask => fun _ => .literal1 (.take (.literal 1))
  | .one => fun _ => .packet1 ⟨.left,false⟩
  | .cutoff => fun _ => .compare (.left false)

def mode (kind : TransformKind) (b : Bool) : SpanWordTransformMachine.Mode :=
  match kind with
  | .mask => .mask b
  | .one => .literal 1
  | .cutoff => .literal 23

def transformInput (kind : TransformKind) (s : Values) : List Bool :=
  match kind with
  | .mask => s.trial | .one => s.difference | .cutoff => s.span

def transformOutput (kind : TransformKind) (s : Values) : List Bool :=
  match kind with
  | .mask => s.difference | .one => s.one | .cutoff => s.cutoff

def transformStore (kind : TransformKind) (s : Values) (word : List Bool) : Values :=
  match kind with
  | .mask => {s with difference := word}
  | .one => {s with one := word}
  | .cutoff => {s with cutoff := word}

/-- Each source transform preserves its input owner and writes only
its already-empty destination. -/
theorem transform_round (kind : TransformKind) (b : Bool) (s : Values) (v : Register)
    (he : transformOutput kind s=[]) :
    let x := transformInput kind s
    let m := mode kind b
    ∃ k≤SpanWordTransformMachine.price x.length+1, ∃ r,
      Ticks (TM2.step machine) k
        ⟨some (transformTag kind (.take m)),v,owned s⟩
        ⟨some (transformNext kind r),r,
          owned (transformStore kind s (SpanWordTransformMachine.word m x))⟩ := by
  dsimp only
  obtain ⟨k,hk,r,h⟩ := SpanWordTransformTM2.encoded_transform (mode kind b) (transformInput kind s) v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact (transformLayout kind) _ _ SpanWordTransformTM2.machine
  · intro p
    cases kind <;> rfl
  · convert h using 1 <;> (congr 1; funext k; cases kind <;> cases k <;>
      simp_all [project,transformLayout,transformSlot,owned,transformInput,transformOutput,
        transformStore,SpanWordTransformTM2.bank,SpanWordTransformMachine.start])
  · intro j hj
    cases kind <;> cases j <;> first | rfl | (exfalso; exact hj .out rfl)

theorem add_round (v : Register) (s : Values) (w x y : ℕ) (hf : x+y<2^w)
    (hp : s.packet=ConditionalMachine.interleave (bits w x) (bits w y))
    (he : s.span=[]) :
    ∃ k≤5*w+3, ∃ r, Ticks (TM2.step machine) k
      ⟨some (.add (.read true)),v,owned s⟩
      ⟨some (.literal23 (.take (.literal 23))),r,owned {s with packet := [],span := bits w (x+y)}⟩ := by
  let c := AdditionMachine.start (ConditionalMachine.interleave (bits w x) (bits w y))
  have hRun := (AdditionMachine.io_correct w x y hf).2
  have hTerm : AdditionTM2.terminal (AdditionMachine.run (5*w+2) c).pc=true := by
    rw [show AdditionMachine.run (5*w+2) c=_ from hRun]; rfl
  obtain ⟨k,hk,r,h⟩ := AdditionTM2.actual_execution (5*w+2) c v hTerm
  rw [show AdditionMachine.run (5*w+2) c=_ from hRun] at h
  refine ⟨k,by omega,r,?_⟩
  apply linked_exact additionLayout Phase.add (fun _ => .literal23 (.take (.literal 23)))
    AdditionTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1)
    all_goals (funext k; cases k <;>
      simp [project,additionLayout,additionSlot,owned,AdditionTM2.bank,AdditionMachine.start,c,hp,he])
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .input rfl) | (exfalso; exact hj .output rfl)

theorem compare_round (v : Register) (s : Values) (w x y : ℕ)
    (hx : x<2^w) (hy : y<2^w) (hs : s.span=bits w x) (hc : s.cutoff=bits w y) :
    ∃ k≤8*w+4, Ticks (TM2.step machine) k
      ⟨some (.compare (.left false)),v,owned s⟩ ⟨some (.done (decide (y≤x))),some (decide (y≤x)),owned s⟩ := by
  obtain ⟨k,hk,h⟩ := PreservedCompareTM2.encoded_compare w x y v
  rw [conditional_spec hx hy] at h
  refine ⟨k,hk,?_⟩
  apply linked_exact compareLayout Phase.compare (fun r => .done (r.getD false))
    PreservedCompareTM2.machine (fun _ => rfl) (v' := some (decide (y≤x))) (s := s) (s' := s)
  · convert h using 1 <;> (congr 1; funext k; cases k <;>
      simp [project,compareLayout,compareSlot,owned,PreservedCompareTM2.bank,PreservedCompareMachine.start,hs,hc])
  · intro _ _
    rfl


private theorem zeros (w : ℕ) : bits w 0=List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [bits,List.replicate_succ] using congrArg (false::·) ih

set_option maxHeartbeats 1200000 in
/-- Complete physical span: literal saturating subtraction, one increment,
and comparison with 23, from two original width-u owners. The residual
trial, difference and one words are preserved exactly as in the source.
The one extra counted transition is the standard pop of the flag bit. -/
theorem physical_span {w N rank : ℕ} (hN : N<2^w) (hk : rank<2^w) (v : Register) :
    let L := w+5
    let d := N-rank
    let T := d+1
    let trial := if N<rank then N else d
    let s0 : Values := {size := bits w N,rank := bits w rank}
    let endVals : Values := {s0 with trial := bits L trial,difference := bits L d,one := bits L 1,span := bits L T,cutoff := bits L 23}
    ∃ ticks≤69*w+341, Ticks (TM2.step machine) ticks
      ⟨some (.packet0 ⟨.left,true⟩),v,owned s0⟩
      ⟨some (.done (decide (23≤T))),some (decide (23≤T)),owned endVals⟩ := by
  dsimp only
  let L := w+5
  let d := N-rank
  let T := d+1
  let trial := if N<rank then N else d
  let b := decide (rank≤N)
  let s0 : Values := {size := bits w N,rank := bits w rank}
  let s1 : Values := {s0 with packet := ConditionalMachine.interleave (bits L N) (bits L rank)}
  let s2 : Values := {s1 with packet := [],trial := b::bits L trial}
  let s3 : Values := {s2 with trial := bits L trial}
  let s4 : Values := {s3 with difference := bits L d}
  let s5 : Values := {s4 with one := bits L 1}
  let s6 : Values := {s5 with packet := ConditionalMachine.interleave (bits L d) (bits L 1)}
  let s7 : Values := {s6 with packet := [],span := bits L T}
  let s8 : Values := {s7 with cutoff := bits L 23}
  have hp : 2^L=32*2^w := by rw [show L=w+5 from rfl,pow_add]; omega
  have hpos : 0<2^w := by positivity
  have hN' : N<2^L := by omega
  have hk' : rank<2^L := by omega
  have hT : T<2^L := by change N-rank+1<2^L; omega
  have h23 : 23<2^L := by omega
  have hmask : SpanWordTransformMachine.word (.mask b) (bits L trial)=bits L d := by
    by_cases h : rank≤N
    · simp [b,h,trial,show ¬N<rank by omega,SpanWordTransformMachine.word_mask_true]
    · simp [b,h,SpanWordTransformMachine.word_mask_false,bits_length,←zeros,d,
        Nat.sub_eq_zero_of_le (by omega : N≤rank)]
  obtain ⟨k0,h0,r0,p0⟩ := pack_round true v s0 rfl (by simp [s0,bits_length])
  have h0' : k0≤SpanPacketMachine.price true w+1 := by simpa [s0,bits_length] using h0
  have p0' : Ticks (TM2.step machine) k0 ⟨some (.packet0 ⟨.left,true⟩),v,owned s0⟩
      ⟨some (.subtract (.left false)),r0,owned s1⟩ := by
    simp only [ite_true,s0] at p0
    rw [SpanPacketMachine.high_zeros hN,SpanPacketMachine.high_zeros hk] at p0
    exact p0
  obtain ⟨k1,h1,r1,p1⟩ := subtract_round r0 s1 L N rank hN' hk' rfl rfl
  have p1' : Ticks (TM2.step machine) k1 ⟨some (.subtract (.left false)),r0,owned s1⟩
      ⟨some .popFlag,r1,owned s2⟩ := p1
  have p2 : Ticks (TM2.step machine) 1 ⟨some .popFlag,r1,owned s2⟩
      ⟨some (.mask (.take (.mask b))),some b,owned s3⟩ := pop_round r1 s2 b (bits L trial) rfl
  obtain ⟨k3,h3,r3,p3⟩ := transform_round .mask b s3 (some b) rfl
  have h3' : k3≤SpanWordTransformMachine.price L+1 := by
    simpa [transformInput,s3,bits_length] using h3
  have p3' : Ticks (TM2.step machine) k3 ⟨some (.mask (.take (.mask b))),some b,owned s3⟩
      ⟨some (.literal1 (.take (.literal 1))),r3,owned s4⟩ := by
    change Ticks (TM2.step machine) k3 ⟨some (.mask (.take (.mask b))),some b,owned s3⟩
      ⟨some (.literal1 (.take (.literal 1))),r3,owned {s3 with difference := SpanWordTransformMachine.word (.mask b) (bits L trial)}⟩ at p3
    rw [hmask] at p3
    exact p3
  obtain ⟨k4,h4,r4,p4⟩ := transform_round .one b s4 r3 rfl
  have h4' : k4≤SpanWordTransformMachine.price L+1 := by
    simpa [transformInput,s4,bits_length] using h4
  have p4' : Ticks (TM2.step machine) k4 ⟨some (.literal1 (.take (.literal 1))),r3,owned s4⟩
      ⟨some (.packet1 ⟨.left,false⟩),r4,owned s5⟩ := by
    change Ticks (TM2.step machine) k4 ⟨some (.literal1 (.take (.literal 1))),r3,owned s4⟩
      ⟨some (.packet1 ⟨.left,false⟩),r4,owned {s4 with one := SpanWordTransformMachine.word (.literal 1) (bits L d)}⟩ at p4
    rw [SpanWordTransformMachine.word_literal,bits_length] at p4
    exact p4
  obtain ⟨k5,h5,r5,p5⟩ := pack_round false r4 s5 rfl (by simp [s5,s4,bits_length])
  have h5' : k5≤SpanPacketMachine.price false L+1 := by
    simpa [s5,s4,bits_length] using h5
  have p5' : Ticks (TM2.step machine) k5 ⟨some (.packet1 ⟨.left,false⟩),r4,owned s5⟩
      ⟨some (.add (.read true)),r5,owned s6⟩ := by
    simpa [s5,s6] using p5
  obtain ⟨k6,h6,r6,p6⟩ := add_round r5 s6 L d 1 hT rfl rfl
  have p6' : Ticks (TM2.step machine) k6 ⟨some (.add (.read true)),r5,owned s6⟩
      ⟨some (.literal23 (.take (.literal 23))),r6,owned s7⟩ := p6
  obtain ⟨k7,h7,r7,p7⟩ := transform_round .cutoff b s7 r6 rfl
  have h7' : k7≤SpanWordTransformMachine.price L+1 := by
    simpa [transformInput,s7,bits_length] using h7
  have p7' : Ticks (TM2.step machine) k7 ⟨some (.literal23 (.take (.literal 23))),r6,owned s7⟩
      ⟨some (.compare (.left false)),r7,owned s8⟩ := by
    change Ticks (TM2.step machine) k7 ⟨some (.literal23 (.take (.literal 23))),r6,owned s7⟩
      ⟨some (.compare (.left false)),r7,owned {s7 with cutoff := SpanWordTransformMachine.word (.literal 23) (bits L T)}⟩ at p7
    rw [SpanWordTransformMachine.word_literal,bits_length] at p7
    exact p7
  obtain ⟨k8,h8,p8⟩ := compare_round r7 s8 L T 23 hT h23 rfl rfl
  have hA := ticks_join p0' p1'
  have hB := ticks_join (ticks_join hA p2) p3'
  have hC := ticks_join (ticks_join hB p4') p5'
  have hD := ticks_join (ticks_join hC p6') p7'
  refine ⟨_,?_,ticks_join hD p8⟩
  simp only [SpanPacketMachine.price,SpanWordTransformMachine.price,ite_true,ite_false,Bool.false_eq_true] at h0' h3' h4' h5' h7'
  unfold L at *
  omega


open Turing.TM2to1 CountedTapeShuttle

def tapePolynomial (w : ℕ) : ℕ :=
  let T := 69*w+341
  T*(1+(2*(w+T)+3))

/-- Standard TM1 simulation of the full linkable span; inputs are the
bank-encoded initial configuration, not an unproved data parser. -/
theorem physical_span_one_tape {w N rank : ℕ} (hN : N<2^w) (hk : rank<2^w)
    (v : Register) (x : TapeCfg Alphabet Phase Register)
    (hx : TrCfg ⟨some (.packet0 ⟨.left,true⟩),v, owned
      {size := bits w N,rank := bits w rank}⟩ x) :
    let L := w+5
    let d := N-rank
    let T := d+1
    let trial := if N<rank then N else d
    ∃ y : TapeCfg Alphabet Phase Register, ∃ ticks≤tapePolynomial w,
      TrCfg ⟨some (.done (decide (23≤T))),some (decide (23≤T)),
        owned {size := bits w N,rank := bits w rank,trial := bits L trial,difference := bits L d,one := bits L 1,span := bits L T,cutoff := bits L 23}⟩ y ∧
      Ticks (TM1.step (tr machine)) ticks x y := by
  dsimp only
  obtain ⟨k,hk',h⟩ := physical_span hN hk v
  have hs : Bounded (owned {size := bits w N,rank := bits w rank}) w := by
    intro b
    cases b <;> simp [owned,bits_length]
  obtain ⟨y,t,ht,hy,he⟩ := translate_run machine h hx w 1 hs stack_calls
  refine ⟨y,t,ht.trans ?_,hy,he⟩
  simp only [tapePolynomial,mul_one,one_mul]
  exact Nat.mul_le_mul hk' (by omega)

end Patience.Orders.Query.SpanTM2
