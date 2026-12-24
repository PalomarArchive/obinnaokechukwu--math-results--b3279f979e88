module
public import Patience.OrdersSqrtTrialMachine
public import Patience.OrdersSpanPacketTM2
public import Patience.OrdersAdditionTM2
public import Patience.OrdersSqrtSquareWireTM2
public import Patience.OrdersMultiplicationTM2
public import Patience.OrdersPreservedCompareTM2
public import Patience.OrdersStackLinker

/-! Standard literal sqrt trial with separate source and candidate owners.
The source comparison only selects a finite flag; no root copy. -/
@[expose] public section
namespace Patience.Orders.Query.SqrtTrialTM2
open Turing Function Patience.Orders.Binary
open StackLinker ConditionalTM2 CountedStackCompiler

abbrev P := SpanPacketTM2.Phase
abbrev A := AdditionTM2.Phase
abbrev W := SqrtSquareWireTM2.Phase
abbrev M := MultiplicationTM2.Phase
abbrev C := PreservedCompareTM2.Phase
abbrev Register := PreservedCompareTM2.Register

inductive Bank
  | radicand | oldRoot | hot | candidate | square | packet | multiplier
  | savedL | savedR | reversed | addAcc | mulSave | mulPacket
  | inner (b : AdditionTM2.Bank)
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool

inductive Phase
  | packet (p : P) | add (p : A) | wire (p : W)
  | multiply (p : M) | compare (p : C) | done (ok : Bool)

instance : Finite Phase := by
  let f : Phase → P ⊕ (A ⊕ (W ⊕ (M ⊕ (C ⊕ Bool))))
    | .packet p => .inl p
    | .add p => .inr (.inl p)
    | .wire p => .inr (.inr (.inl p))
    | .multiply p => .inr (.inr (.inr (.inl p)))
    | .compare p => .inr (.inr (.inr (.inr (.inl p))))
    | .done b => .inr (.inr (.inr (.inr (.inr b))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])
instance : Inhabited Phase := ⟨.packet ⟨.left,false⟩⟩

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def packSlot : SpanPacketTM2.Bank → Bank
  | .left => .oldRoot | .right => .hot | .saveL => .savedL
  | .saveR => .savedR | .reversed => .reversed | .packet => .packet
def packLayout : Layout SpanPacketTM2.Alphabet Alphabet :=
  ⟨⟨packSlot,by decide⟩,fun _ => Equiv.refl Bool⟩

def addSlot : AdditionTM2.Bank → Bank
  | .input => .packet | .acc => .addAcc | .output => .candidate
def addLayout : Layout AdditionTM2.Alphabet Alphabet :=
  ⟨⟨addSlot,by decide⟩,fun _ => Equiv.refl Bool⟩

def wireSlot : SqrtSquareWireTM2.Bank → Bank
  | .source => .candidate | .saved => .savedL | .reverse => .multiplier
def wireLayout : Layout SqrtSquareWireTM2.Alphabet Alphabet :=
  ⟨⟨wireSlot,by decide⟩,fun _ => Equiv.refl Bool⟩

def mulSlot : MultiplicationTM2.Bank → Bank
  | .multiplier => .multiplier | .factor => .candidate | .accumulator => .square
  | .saved => .mulSave | .packet => .mulPacket | .inner b => .inner b
def mulLayout : Layout MultiplicationTM2.Alphabet Alphabet :=
  ⟨⟨mulSlot,by decide⟩,fun _ => Equiv.refl Bool⟩

def cmpSlot : PreservedCompareTM2.Bank → Bank
  | .left => .radicand | .right => .square | .saveL => .savedL | .saveR => .savedR
def cmpLayout : Layout PreservedCompareTM2.Alphabet Alphabet :=
  ⟨⟨cmpSlot,by decide⟩,fun _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .packet p => relocate packLayout Phase.packet (fun _ => .add (.read true)) (SpanPacketTM2.machine p)
  | .add p => relocate addLayout Phase.add (fun _ => .wire .read) (AdditionTM2.machine p)
  | .wire p => relocate wireLayout Phase.wire (fun _ => .multiply (.initRead,.done)) (SqrtSquareWireTM2.machine p)
  | .multiply p => relocate mulLayout Phase.multiply (fun _ => .compare (.left false)) (MultiplicationTM2.machine p)
  | .compare p => relocate cmpLayout Phase.compare (fun b => .done (b.getD false)) (PreservedCompareTM2.machine p)
  | .done _ => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | packet p => rw [machine,relocate_calls]; exact SpanPacketTM2.stack_calls p
  | add p => rw [machine,relocate_calls]; exact AdditionTM2.stack_calls p
  | wire p => rw [machine,relocate_calls]; exact SqrtSquareWireTM2.stack_calls p
  | multiply p => rw [machine,relocate_calls]; exact MultiplicationTM2.stack_calls p
  | compare p => rw [machine,relocate_calls]; exact PreservedCompareTM2.stack_calls p
  | done _ => exact Nat.zero_le _

structure Values where
  radicand : List Bool := []
  oldRoot : List Bool := []
  hot : List Bool := []
  candidate : List Bool := []
  square : List Bool := []
  packet : List Bool := []
  multiplier : List Bool := []

def owned (s : Values) : Stacks
  | .radicand => s.radicand | .oldRoot => s.oldRoot | .hot => s.hot
  | .candidate => s.candidate | .square => s.square | .packet => s.packet
  | .multiplier => s.multiplier | _ => []

private theorem linked_exact {B L : Type} [DecidableEq B] {Γ : B → Type}
    (e : Layout Γ Alphabet) (tag : L → Phase) (finish : Register → Phase)
    (child : L → TM2.Stmt Γ L Register)
    (hc : ∀ p, machine (tag p)=relocate e tag finish (child p))
    {p : L} {v v' : Register} {s s' : Values} {n : ℕ}
    (h : Ticks (TM2.step child) n ⟨some p,v,project e (owned s)⟩
      ⟨none,v',project e (owned s')⟩)
    (hf : ∀ j, (∀ k, j≠e.slot k) → owned s' j=owned s j) :
    Ticks (TM2.step machine) n ⟨some (tag p),v,owned s⟩
      ⟨some (finish v'),v',owned s'⟩ := by
  obtain ⟨t,ht,hP,hF⟩ := halt_to_next e tag finish child machine hc h
    (b := ⟨some (tag p),v,owned s⟩) ⟨rfl,rfl,rfl⟩
  have hS : t=owned s' := by
    funext j
    by_cases hm : ∃ k, j=e.slot k
    · obtain ⟨k,rfl⟩ := hm
      exact (List.map_injective_iff.mpr (e.symbols k).symm.injective) (congrFun hP k)
    · have hn : ∀ k, j≠e.slot k := fun k hk => hm ⟨k,hk⟩
      exact (hF _ hn).trans (hf _ hn).symm
  simpa only [hS] using ht

/-- Pack the old root and supplied onehot, restoring both originals. -/
theorem pack_round (w r hot : ℕ) (s : Values) (v : Register)
    (hr : s.oldRoot=bits w r) (hh : s.hot=bits w hot) (hp : s.packet=[]) :
    ∃ k≤14*w+6, ∃ z, Ticks (TM2.step machine) k
      ⟨some (.packet ⟨.left,false⟩),v,owned s⟩
      ⟨some (.add (.read true)),z,owned {s with packet:=ConditionalMachine.interleave (bits w r) (bits w hot)}⟩ := by
  obtain ⟨k,hk,z,h⟩ := SpanPacketTM2.encoded_packet false (bits w r) (bits w hot) (by simp [bits_length]) v
  have hk' : k≤14*w+6 := by simpa [SpanPacketMachine.price,bits_length] using hk
  refine ⟨k,hk',z,?_⟩
  apply linked_exact packLayout Phase.packet (fun _ => .add (.read true)) SpanPacketTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext k; cases k <;>
      simp [project,packLayout,packSlot,owned,SpanPacketTM2.bank,SpanPacketMachine.start,hr,hh,hp])
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .packet rfl)


theorem add_round (w r hot : ℕ) (s : Values) (v : Register) (hf : r+hot<2^w)
    (hp : s.packet=ConditionalMachine.interleave (bits w r) (bits w hot)) (he : s.candidate=[]) :
    ∃ k≤5*w+3, ∃ z, Ticks (TM2.step machine) k
      ⟨some (.add (.read true)),v,owned s⟩
      ⟨some (.wire .read),z,owned {s with packet:=[],candidate:=bits w (r+hot)}⟩ := by
  let c := AdditionMachine.start (ConditionalMachine.interleave (bits w r) (bits w hot))
  have hRun := (AdditionMachine.io_correct w r hot hf).2
  have hTerm : AdditionTM2.terminal (AdditionMachine.run (5*w+2) c).pc=true := by
    rw [show AdditionMachine.run (5*w+2) c=_ from hRun]; rfl
  obtain ⟨k,hk,z,h⟩ := AdditionTM2.actual_execution (5*w+2) c v hTerm
  rw [show AdditionMachine.run (5*w+2) c=_ from hRun] at h
  refine ⟨k,by omega,z,?_⟩
  apply linked_exact addLayout Phase.add (fun _ => .wire .read) AdditionTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext k; cases k <;>
      simp [project,addLayout,addSlot,owned,AdditionTM2.bank,AdditionMachine.start,c,hp,he])
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .input rfl) | (exfalso; exact hj .output rfl)

theorem wire_round (w b : ℕ) (s : Values) (v : Register)
    (hc : s.candidate=bits w b) (hm : s.multiplier=[]) :
    ∃ k≤5*w+3, ∃ z, Ticks (TM2.step machine) k
      ⟨some (.wire .read),v,owned s⟩
      ⟨some (.multiply (.initRead,.done)),z,owned {s with multiplier:=(bits w b).reverse}⟩ := by
  obtain ⟨k,hk,z,h⟩ := SqrtSquareWireTM2.encoded_wire (bits w b) v
  refine ⟨k,by simpa [bits_length] using hk,z,?_⟩
  apply linked_exact wireLayout Phase.wire (fun _ => .multiply (.initRead,.done))
    SqrtSquareWireTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext k; cases k <;>
      simp [project,wireLayout,wireSlot,owned,SqrtSquareWireTM2.bank,SqrtSquareWireMachine.start,hc,hm])
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .reverse rfl)

theorem multiply_round (w b : ℕ) (s : Values) (v : Register)
    (hb : b<2^w) (hs : b*b<2^w)
    (hc : s.candidate=bits w b) (hm : s.multiplier=(bits w b).reverse) (he : s.square=[]) :
    ∃ k≤20*w^2+17*w+4, ∃ z, Ticks (TM2.step machine) k
      ⟨some (.multiply (.initRead,.done)),v,owned s⟩
      ⟨some (.compare (.left false)),z,owned {s with multiplier:=[],square:=bits w (b*b)}⟩ := by
  obtain ⟨k,hk,z,h⟩ := MultiplicationTM2.encoded_product w b b hb hb hs v
  refine ⟨k,hk,z,?_⟩
  apply linked_exact mulLayout Phase.multiply (fun _ => .compare (.left false))
    MultiplicationTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext k; cases k <;>
      simp [project,mulLayout,mulSlot,owned,MultiplicationTM2.bank,MultiplicationMachine.start,
        MultiplicationMachine.cleanInner,AdditionTM2.bank,hc,hm,he])
    all_goals cases ‹AdditionTM2.Bank› <;> rfl
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .multiplier rfl) | (exfalso; exact hj .accumulator rfl)

theorem compare_round (w a sq : ℕ) (s : Values) (v : Register)
    (ha : s.radicand=bits w a) (hs : s.square=bits w sq) :
    let ok := (conditional w a sq).1.2
    ∃ k≤8*w+4, Ticks (TM2.step machine) k
      ⟨some (.compare (.left false)),v,owned s⟩
      ⟨some (.done ok),some ok,owned s⟩ := by
  dsimp only
  obtain ⟨k,hk,h⟩ := PreservedCompareTM2.encoded_compare w a sq v
  refine ⟨k,hk,?_⟩
  apply linked_exact cmpLayout Phase.compare (fun r => .done (r.getD false))
    PreservedCompareTM2.machine (fun _ => rfl)
    (v' := some (conditional w a sq).1.2) (s := s) (s' := s)
  · convert h using 1 <;> (congr 1; funext k; cases k <;>
      simp [project,cmpLayout,cmpSlot,owned,PreservedCompareTM2.bank,PreservedCompareMachine.start,ha,hs])
  · intro _ _
    rfl

/-- Complete source trial, preserving the old root and candidate
separately until the actual accept flag selects one. -/
theorem physical_trial {w a r n : ℕ} (hb : r+2^n<2^w)
    (hs : (r+2^n)*(r+2^n)<2^w) (v : Register) :
    let b := r+2^n
    let ok := (conditional w a (b*b)).1.2
    let s : Values := {radicand:=bits w a,oldRoot:=bits w r,hot:=bits w (2^n)}
    ∃ k≤20*w^2+49*w+20, Ticks (TM2.step machine) k
      ⟨some (.packet ⟨.left,false⟩),v,owned s⟩
      ⟨some (.done ok),some ok,owned {s with candidate:=bits w b,square:=bits w (b*b)}⟩ := by
  dsimp only
  let b := r+2^n
  let ok := (conditional w a (b*b)).1.2
  let s0 : Values := {radicand:=bits w a,oldRoot:=bits w r,hot:=bits w (2^n)}
  let s1 : Values := {s0 with packet:=ConditionalMachine.interleave (bits w r) (bits w (2^n))}
  let s2 : Values := {s1 with packet:=[],candidate:=bits w b}
  let s3 : Values := {s2 with multiplier:=(bits w b).reverse}
  let s4 : Values := {s3 with multiplier:=[],square:=bits w (b*b)}
  obtain ⟨k0,h0,z0,p0⟩ := pack_round w r (2^n) s0 v rfl rfl rfl
  obtain ⟨k1,h1,z1,p1⟩ := add_round w r (2^n) s1 z0 hb rfl rfl
  obtain ⟨k2,h2,z2,p2⟩ := wire_round w b s2 z1 rfl rfl
  obtain ⟨k3,h3,z3,p3⟩ := multiply_round w b s3 z2 hb hs rfl rfl rfl
  obtain ⟨k4,h4,p4⟩ := compare_round w a (b*b) s4 z3 rfl rfl
  refine ⟨k0+k1+k2+k3+k4,by omega,?_⟩
  exact ticks_join (ticks_join (ticks_join (ticks_join p0 p1) p2) p3) p4

end Patience.Orders.Query.SqrtTrialTM2
