module
public import Patience.OrdersRecipeUnaryDecodeTM2
public import Patience.OrdersSqrtSquareWireTM2
public import Patience.OrdersStackLinker

/-! # Standard binary-to-unary from original bit order
The actual restored reversal emits the physical MSB operand in place.
The stock decoder consumes it and its finite returned register selects
the unique owning unary output bank. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeBinaryToUnaryTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | original | saved | reverse | a0 | a1
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .original | .saved | .reverse => Bool
  | .a0 | .a1 => Unit

instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .original | .saved | .reverse => inferInstanceAs (Fintype Bool)
  | .a0 | .a1 => inferInstanceAs (Fintype Unit)

abbrev Register := RecipeUnaryDecodeTM2.Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

inductive Phase
  | wire (q : SqrtSquareWireTM2.Phase)
  | count (q : RecipeUnaryDecodeTM2.Phase)
  | done

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def wireSlot : SqrtSquareWireTM2.Bank → Bank
  | .source => .original
  | .saved => .saved
  | .reverse => .reverse

def numberSlot : RecipeUnaryDecodeTM2.Bank → Bank
  | .bits => .reverse
  | .a0 => .a0
  | .a1 => .a1

def wireLayout : Layout SqrtSquareWireTM2.Alphabet Alphabet :=
  ⟨⟨wireSlot,by intro a b h;cases a <;> cases b <;> simp_all [wireSlot]⟩,
    fun k => match k with
      | .source | .saved | .reverse => Equiv.refl Bool⟩

def numberLayout : Layout RecipeUnaryDecodeTM2.Alphabet Alphabet :=
  ⟨⟨numberSlot,by intro a b h;cases a <;> cases b <;> simp_all [numberSlot]⟩,
    fun k => match k with
      | .bits => Equiv.refl Bool
      | .a0 | .a1 => Equiv.refl Unit⟩

def machine : Phase → Stmt
  | .wire q => relocate wireLayout Phase.wire (fun _ => .count (.read,false)) (SqrtSquareWireTM2.machine q)
  | .count q => relocate numberLayout Phase.count (fun _ => .done) (RecipeUnaryDecodeTM2.machine q)
  | .done => .halt

def owned (a : Bool) (x : List Bool) (u : List Unit) : Stacks
  | .original => x
  | .saved | .reverse => []
  | .a0 => if a then [] else u
  | .a1 => if a then u else []

def initial (x : List Bool) (r : Register) : Cfg :=
  ⟨some (.wire .read),r,owned false x []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | wire q => rw [machine,relocate_calls]; exact SqrtSquareWireTM2.stack_calls q
  | count q => rw [machine,relocate_calls]; exact RecipeUnaryDecodeTM2.stack_calls q
  | done => exact Nat.zero_le _

private theorem wire_source (s : Stacks) :
    project wireLayout s SqrtSquareWireTM2.Bank.source=s (wireSlot SqrtSquareWireTM2.Bank.source) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem wire_saved (s : Stacks) :
    project wireLayout s SqrtSquareWireTM2.Bank.saved=s (wireSlot SqrtSquareWireTM2.Bank.saved) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem wire_reverse (s : Stacks) :
    project wireLayout s SqrtSquareWireTM2.Bank.reverse=s (wireSlot SqrtSquareWireTM2.Bank.reverse) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem number_bits (s : Stacks) :
    project numberLayout s RecipeUnaryDecodeTM2.Bank.bits=s (numberSlot RecipeUnaryDecodeTM2.Bank.bits) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem number_a0 (s : Stacks) :
    project numberLayout s RecipeUnaryDecodeTM2.Bank.a0=s (numberSlot RecipeUnaryDecodeTM2.Bank.a0) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem number_a1 (s : Stacks) :
    project numberLayout s RecipeUnaryDecodeTM2.Bank.a1=s (numberSlot RecipeUnaryDecodeTM2.Bank.a1) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

theorem encoded_binary_to_unary {w n : ℕ} (h : n<2^w) (r : Register) :
    ∃ k≤RecipeBinaryToUnaryMachine.price w n+2, ∃ a,
      Ticks (TM2.step machine) k (initial (bits w n) r)
        ⟨none,some a,owned a (bits w n) (List.replicate n ())⟩ := by
  let x := bits w n
  obtain ⟨i,hi,v,hI⟩ := SqrtSquareWireTM2.encoded_wire x r
  have h0 : Related wireLayout Phase.wire (fun _ => .count (.read,false))
      (SqrtSquareWireTM2.active (SqrtSquareWireMachine.start x) r) (initial x r) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    cases j with
    | source => rw [wire_source];rfl
    | saved => rw [wire_saved];rfl
    | reverse => rw [wire_reverse];rfl
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next wireLayout Phase.wire (fun _ => .count (.read,false))
    SqrtSquareWireTM2.machine machine (fun _ => rfl) hI h0
  let q : Cfg := ⟨some (.count (.read,false)),v,s⟩
  have h1 : Related numberLayout Phase.count (fun _ => .done)
      (RecipeUnaryDecodeTM2.active ⟨.read,x.reverse,[],[]⟩ false v) q := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    cases j with
    | bits =>
      rw [number_bits]
      have e := congrFun hP SqrtSquareWireTM2.Bank.reverse
      rw [wire_reverse] at e
      exact e
    | a0 =>
      rw [number_a0]
      exact hF .a0 (by intro k;cases k <;> decide)
    | a1 =>
      rw [number_a1]
      exact hF .a1 (by intro k;cases k <;> decide)
  obtain ⟨j,hj,a,hJ⟩ := RecipeUnaryDecodeTM2.encoded_msb h false v
  obtain ⟨t,hT,hQ,hG⟩ := halt_to_next numberLayout Phase.count (fun _ => .done)
    RecipeUnaryDecodeTM2.machine machine (fun _ => rfl) hJ h1
  have ht : t=owned a x (List.replicate n ()) := by
    funext j
    cases j with
    | original =>
      have e := congrFun hP SqrtSquareWireTM2.Bank.source
      rw [wire_source] at e
      exact (hG .original (by intro k;cases k <;> decide)).trans e
    | saved =>
      have e := congrFun hP SqrtSquareWireTM2.Bank.saved
      rw [wire_saved] at e
      exact (hG .saved (by intro k;cases k <;> decide)).trans e
    | reverse =>
      have e := congrFun hQ RecipeUnaryDecodeTM2.Bank.bits
      rw [number_bits] at e
      exact e
    | a0 =>
      have e := congrFun hQ RecipeUnaryDecodeTM2.Bank.a0
      rw [number_a0] at e
      exact e
    | a1 =>
      have e := congrFun hQ RecipeUnaryDecodeTM2.Bank.a1
      rw [number_a1] at e
      exact e
  rw [ht] at hT
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,some a,owned a x (List.replicate n ())⟩
      ⟨none,some a,owned a x (List.replicate n ())⟩ := ticks_one rfl
  refine ⟨i+j+1,?_,a,ticks_join (ticks_join hS hT) stop⟩
  simp only [x,bits_length] at hi
  unfold RecipeBinaryToUnaryMachine.price
  omega

end Patience.Orders.Query.RecipeBinaryToUnaryTM2
