module
public import Patience.OrdersSpanPacketTM2
public import Patience.OrdersSpanWordTransformTM2
public import Patience.OrdersAdditionTM2
public import Patience.OrdersStackLinker
public import Patience.OrdersCapArithmeticMachine

/-! # Original CapArithmetic.add1 with real linked finite-stack execution
Use the original literal builder, operand interleaver and adder in the
same order as the source. The two operand banks and owning packet bank
are each passed in place. Every intermediate input is an actual final
stack of the preceding stage, not a reconstructed binary word. -/
@[expose] public section
namespace Patience.Orders.Query.CapIncrementTM2
open Turing Function Patience.Orders.Binary
open StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls Bounded)

inductive Bank
  | source | litSave | litRev | literal | saveL | saveR | reverse | packet | acc | out
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Register := AdditionTM2.Register

inductive Phase
  | lit (p : SpanWordTransformTM2.Phase)
  | packet (p : SpanPacketTM2.Phase)
  | add (p : AdditionTM2.Phase)
  | done

instance : Finite Phase := by
  let f : Phase → SpanWordTransformTM2.Phase ⊕ (SpanPacketTM2.Phase ⊕ (AdditionTM2.Phase ⊕ Unit))
    | .lit q => .inl q
    | .packet q => .inr (.inl q)
    | .add q => .inr (.inr (.inl q))
    | .done => .inr (.inr (.inr ()))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

instance phaseInitial : Inhabited Phase := ⟨.lit (.take (.literal 1))⟩
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := Bank → List Bool

def litSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .source | .save => .litSave | .rev => .litRev | .out => .literal

def packetSlot : SpanPacketTM2.Bank → Bank
  | .left => .source | .right => .literal | .saveL => .saveL
  | .saveR => .saveR | .reversed => .reverse | .packet => .packet

def addSlot : AdditionTM2.Bank → Bank
  | .input => .packet | .acc => .acc | .output => .out

def litLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨litSlot,by intro a b h; cases a <;> cases b <;> simp_all [litSlot]⟩,
    fun _ => Equiv.refl Bool⟩

def packetLayout : Layout SpanPacketTM2.Alphabet Alphabet :=
  ⟨⟨packetSlot,by intro a b h; cases a <;> cases b <;> simp_all [packetSlot]⟩,
    fun _ => Equiv.refl Bool⟩

def addLayout : Layout AdditionTM2.Alphabet Alphabet :=
  ⟨⟨addSlot,by intro a b h; cases a <;> cases b <;> simp_all [addSlot]⟩,
    fun _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .lit p => relocate litLayout Phase.lit (fun _ => .packet ⟨.left,false⟩) (SpanWordTransformTM2.machine p)
  | .packet p => relocate packetLayout Phase.packet (fun _ => .add (.read true)) (SpanPacketTM2.machine p)
  | .add p => relocate addLayout Phase.add (fun _ => .done) (AdditionTM2.machine p)
  | .done => .halt

def input (bs : List Bool) : Cfg := TM2.init Bank.source bs

def owned (source literal out : List Bool) : Stacks
  | .source => source
  | .literal => literal
  | .out => out
  | _ => []

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | lit p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | packet p => rw [machine,relocate_calls]; exact SpanPacketTM2.stack_calls p
  | add p => rw [machine,relocate_calls]; exact AdditionTM2.stack_calls p
  | done => exact Nat.zero_le _

private theorem lit_proj (s : Stacks) (k : SpanWordTransformTM2.Bank) :
    project litLayout s k=s (litSlot k) := by
  change (s (litSlot k)).map id=s (litSlot k)
  rw [List.map_id_fun]; rfl

private theorem packet_proj (s : Stacks) (k : SpanPacketTM2.Bank) :
    project packetLayout s k=s (packetSlot k) := by
  change (s (packetSlot k)).map id=s (packetSlot k)
  rw [List.map_id_fun]; rfl

private theorem add_proj (s : Stacks) (k : AdditionTM2.Bank) :
    project addLayout s k=s (addSlot k) := by
  change (s (addSlot k)).map id=s (addSlot k)
  rw [List.map_id_fun]; rfl

theorem encoded_increment {w x : ℕ} (h : x+1<2^w) :
    ∃ n≤26*w+14, ∃ v,
      Ticks (TM2.step machine) n (input (bits w x)) ⟨none,v,owned (bits w x) (bits w 1) (bits w (x+1))⟩ := by
  let xs := bits w x
  let lit := bits w 1
  let ys := bits w (x+1)
  let p := ConditionalMachine.interleave xs lit
  obtain ⟨a,ha,u,hA⟩ := SpanWordTransformTM2.encoded_literal 1 xs none
  rw [bits_length] at hA ha
  have h0 : Related litLayout Phase.lit (fun _ => .packet ⟨.left,false⟩)
      (SpanWordTransformTM2.active (SpanWordTransformMachine.start (.literal 1) xs) none) (input xs) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [lit_proj]
    cases k <;> rfl
  obtain ⟨sa,hSa,hLa,hFa⟩ := halt_to_next litLayout Phase.lit (fun _ => .packet ⟨.left,false⟩)
    SpanWordTransformTM2.machine machine (fun _ => rfl) hA h0
  let q : Cfg := ⟨some (.packet ⟨.left,false⟩),u,sa⟩
  have h1 : Related packetLayout Phase.packet (fun _ => .add (.read true))
      (SpanPacketTM2.active (SpanPacketMachine.start false xs lit) u) q := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [packet_proj]
    cases k with
    | left =>
      have e := congrFun hLa SpanWordTransformTM2.Bank.src
      rw [lit_proj] at e
      exact e
    | right =>
      have e := congrFun hLa SpanWordTransformTM2.Bank.out
      rw [lit_proj] at e
      exact e
    | saveL | saveR | reversed | packet =>
      apply hFa
      intro k; cases k <;> decide
  have hh : xs.length=lit.length := by simp only [xs,lit,bits_length]
  obtain ⟨b,hb,v,hB⟩ := SpanPacketTM2.encoded_packet false xs lit hh u
  simp only [xs,bits_length,SpanPacketMachine.price,Bool.false_eq_true,ite_false] at hb
  simp only [Bool.false_eq_true,ite_false,List.replicate_zero,List.append_nil] at hB
  obtain ⟨sb,hSb,hLb,hFb⟩ := halt_to_next packetLayout Phase.packet (fun _ => .add (.read true))
    SpanPacketTM2.machine machine (fun _ => rfl) hB h1
  let d : Cfg := ⟨some (.add (.read true)),v,sb⟩
  have hFb' : ∀ j, (∀ k, j≠packetLayout.slot k) → sb j=sa j := hFb
  have h2 : Related addLayout Phase.add (fun _ => .done)
      (AdditionTM2.active (AdditionMachine.start p) v) d := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [add_proj]
    change sb (addSlot k)=_
    cases k with
    | input =>
      have e := congrFun hLb SpanPacketTM2.Bank.packet
      rw [packet_proj] at e
      exact e
    | acc =>
      change sb Bank.acc = []
      rw [hFb' Bank.acc (by intro k; cases k <;> decide)]
      apply hFa
      intro k; cases k <;> decide
    | output =>
      change sb Bank.out = []
      rw [hFb' Bank.out (by intro k; cases k <;> decide)]
      apply hFa
      intro k; cases k <;> decide
  have he := (AdditionMachine.io_correct w x 1 h).2
  have hDone : AdditionTM2.terminal (AdditionMachine.run (5*w+2) (AdditionMachine.start p)).pc=true := by
    rw [he];rfl
  obtain ⟨c,hc,v',hC⟩ := AdditionTM2.actual_execution _ (AdditionMachine.start p) v hDone
  rw [he] at hC
  obtain ⟨sc,hSc,hLc,hFc⟩ := halt_to_next addLayout Phase.add (fun _ => .done)
    AdditionTM2.machine machine (fun _ => rfl) hC h2
  have hFc' : ∀ j, (∀ k, j≠addLayout.slot k) → sc j=sb j := hFc
  have hs : sc=owned xs lit ys := by
    funext k
    cases k with
    | packet | acc | out =>
      first
      | have e := congrFun hLc AdditionTM2.Bank.input; rw [add_proj] at e; exact e
      | have e := congrFun hLc AdditionTM2.Bank.acc; rw [add_proj] at e; exact e
      | have e := congrFun hLc AdditionTM2.Bank.output; rw [add_proj] at e; exact e
    | source | literal | saveL | saveR | reverse =>
      rw [hFc' _ (by intro k; cases k <;> decide)]
      first
      | have e := congrFun hLb SpanPacketTM2.Bank.left; rw [packet_proj] at e; exact e
      | have e := congrFun hLb SpanPacketTM2.Bank.right; rw [packet_proj] at e; exact e
      | have e := congrFun hLb SpanPacketTM2.Bank.saveL; rw [packet_proj] at e; exact e
      | have e := congrFun hLb SpanPacketTM2.Bank.saveR; rw [packet_proj] at e; exact e
      | have e := congrFun hLb SpanPacketTM2.Bank.reversed; rw [packet_proj] at e; exact e
    | litSave | litRev =>
      rw [hFc' _ (by intro k; cases k <;> decide),hFb' _ (by intro k; cases k <;> decide)]
      first
      | have e := congrFun hLa SpanWordTransformTM2.Bank.save; rw [lit_proj] at e; exact e
      | have e := congrFun hLa SpanWordTransformTM2.Bank.rev; rw [lit_proj] at e; exact e
  have fin : Ticks (TM2.step machine) 1 ⟨some .done,v',sc⟩ ⟨none,v',sc⟩ := ticks_one rfl
  refine ⟨a+b+c+1,by omega,v',?_⟩
  rw [←hs]
  exact ticks_join (ticks_join (ticks_join hSa hSb) hSc) fin

theorem source_endpoint {w x : ℕ} (h : x+1<2^w) :
    let out := CapArithmeticMachine.Result.mk (bits w x) (bits w 1) [] [] (bits w (x+1))
    CapArithmeticMachine.Within (26*w+13) (CapArithmeticMachine.start .add1 (bits w x)) (.done out) ∧
    ∃ n≤26*w+14, ∃ v, Ticks (TM2.step machine) n (input (bits w x))
      ⟨none,v,owned out.source out.literal out.out⟩ :=
  ⟨CapArithmeticMachine.physical_add1 h,encoded_increment h⟩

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
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def tapeInput (bs : List Bool) : TapeCfg Alphabet Phase Register :=
  TM1.init (trInit Bank.source bs)

theorem tape_input_related (bs : List Bool) : TrCfg (input bs) (tapeInput bs) :=
  trCfg_init (Γ := Alphabet) (Λ := Phase) (σ := Register) Bank.source bs

theorem input_ownership (bs : List Bool) : (input bs).stk=owned bs [] [] := by
  funext k
  cases k <;> rfl

theorem input_bound (bs : List Bool) : Bounded (input bs).stk bs.length := by
  intro k
  cases k <;> first | exact le_rfl | exact Nat.zero_le _

theorem encoded_increment_one_tape {w x : ℕ} (h : x+1<2^w) :
    ∃ z : TapeCfg Alphabet Phase Register, ∃ t≤(26*w+14)*(54*w+32), ∃ v,
      TrCfg ⟨none,v,owned (bits w x) (bits w 1) (bits w (x+1))⟩ z ∧
      Ticks (TM1.step (tr machine)) t (tapeInput (bits w x)) z := by
  obtain ⟨n,hn,v,ht⟩ := encoded_increment h
  have hb : Bounded (input (bits w x)).stk w := by simpa only [bits_length] using input_bound (bits w x)
  obtain ⟨z,t,ht',hr,hs⟩ := CountedStackCompiler.translate_run machine ht
    (tape_input_related _) w 1 hb stack_calls
  exact ⟨z,t,ht'.trans (Nat.mul_le_mul hn (by omega)),v,hr,hs⟩

end Patience.Orders.Query.CapIncrementTM2
