module
public import Patience.OrdersCapWidthTM2
public import Patience.OrdersSqrtSquareWireTM2
public import Patience.OrdersDivisionTM2
public import Patience.OrdersRecipeStartStockQuotient

/-! # Original startStock quotient after physical reserve ownership
The actual divisor widener makes its unary width count and a genuinely
distinct word. Reverse-copy preserves the cap before original division.
No atomic copy, widening, or quotient computation is assumed. -/
@[expose] public section
namespace Patience.Orders.Query.StartStockQuotientTailTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | cap | stock | count | wide | wideScratch | capScratch | capRev
  | quotient | remainder | save | packet | inner (k : ConditionalTM2.Bank)
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .count => Unit
  | _ => Bool
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Register := DivisionTM2.Register

inductive Phase
  | widen (q : CapWidthTM2.Phase)
  | wire (q : SqrtSquareWireTM2.Phase)
  | divide (q : DivisionTM2.Phase)
  | done

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def widenSlot : CapWidthTM2.Bank → Bank
  | .source => .stock | .scratch => .wideScratch | .output => .wide | .count => .count

def wireSlot : SqrtSquareWireTM2.Bank → Bank
  | .source => .cap | .saved => .capScratch | .reverse => .capRev

def divideSlot : DivisionTM2.Bank → Bank
  | .dividend => .capRev | .divisor => .wide | .quotient => .quotient
  | .remainder => .remainder | .saved => .save | .packet => .packet | .inner k => .inner k

def widenLayout : Layout CapWidthTM2.Alphabet Alphabet :=
  ⟨⟨widenSlot,by intro k l e;cases k <;> cases l <;> simp_all [widenSlot]⟩,
    fun k => match k with
      | .count => Equiv.refl Unit
      | .source | .scratch | .output => Equiv.refl Bool⟩

def wireLayout : Layout SqrtSquareWireTM2.Alphabet Alphabet :=
  ⟨⟨wireSlot,by intro k l e;cases k <;> cases l <;> simp_all [wireSlot]⟩,
    fun k => match k with | .source | .saved | .reverse => Equiv.refl Bool⟩

def divideLayout : Layout DivisionTM2.Alphabet Alphabet :=
  ⟨⟨divideSlot,by intro k l e;cases k <;> cases l <;> simp_all [divideSlot]⟩,
    fun k => match k with
      | .dividend | .divisor | .quotient | .remainder | .saved | .packet | .inner _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .widen q => relocate widenLayout Phase.widen (fun _ => .wire .read) (CapWidthTM2.machine q)
  | .wire q => relocate wireLayout Phase.wire (fun _ => .divide (.initRead,.done))
      (SqrtSquareWireTM2.machine q)
  | .divide q => relocate divideLayout Phase.divide (fun _ => .done) (DivisionTM2.machine q)
  | .done => .halt

def owned (x stock wide q r : List Bool) (n : List Unit) : Stacks
  | .cap => x | .stock => stock | .wide => wide | .quotient => q | .remainder => r | .count => n
  | .wideScratch | .capScratch | .capRev | .save | .packet | .inner _ => []

def initial (x stock : List Bool) (v : Register) : Cfg :=
  ⟨some (.widen (.scan,1)),v,owned x stock [] [] [] []⟩

def price (w : ℕ) := 22*w^2+52*w+19

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | widen q => rw [machine,relocate_calls]; exact CapWidthTM2.stack_calls q
  | wire q => rw [machine,relocate_calls]; exact SqrtSquareWireTM2.stack_calls q
  | divide q => rw [machine,relocate_calls]; exact DivisionTM2.stack_calls q
  | done => exact Nat.zero_le _

private def widenBank (s : Stacks) : ∀ k : CapWidthTM2.Bank,List (CapWidthTM2.Alphabet k)
  | .source => s .stock | .scratch => s .wideScratch | .output => s .wide | .count => s .count

private theorem widenView (s : Stacks) (k : CapWidthTM2.Bank) :
    project widenLayout s k=widenBank s k := by
  cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

private def wireBank (s : Stacks) : SqrtSquareWireTM2.Bank → List Bool
  | .source => s .cap | .saved => s .capScratch | .reverse => s .capRev

private theorem wireView (s : Stacks) (k : SqrtSquareWireTM2.Bank) :
    project wireLayout s k=wireBank s k := by
  cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

private def divideBank (s : Stacks) : DivisionTM2.Bank → List Bool
  | .dividend => s .capRev | .divisor => s .wide | .quotient => s .quotient
  | .remainder => s .remainder | .saved => s .save | .packet => s .packet | .inner k => s (.inner k)

private theorem divideView (s : Stacks) (k : DivisionTM2.Bank) :
    project divideLayout s k=divideBank s k := by
  cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

theorem encoded_quotient_tail {w R d : ℕ} (hR : R<2^w) (hd : d<2^w) (hp : 0<d) (v : Register) :
    ∃ k≤price w, ∃ z, Ticks (TM2.step machine) k (initial (bits w R) (bits w d) v)
      ⟨none,z,owned (bits w R) [] (bits (w+1) d) (bits w (R/d)) (bits (w+1) (R%d))
        (List.replicate (w+1) ())⟩ := by
  let x := bits w R
  let a := bits w d
  let b := bits (w+1) d
  let u := List.replicate (w+1) ()
  let q := bits w (R/d)
  let r := bits (w+1) (R%d)
  let ini := initial x a v
  obtain ⟨i,hi,z,hI⟩ := CapWidthTM2.encoded_width 1 a v
  change i≤5*a.length+6 at hi
  rw [show a.length=w from bits_length _ _] at hi
  have widen : a++[false]=b := by exact SpanPacketMachine.high_zeros (k := 1) hd
  have h0 : Related widenLayout Phase.widen (fun _ => .wire .read)
      (CapWidthTM2.active (CapWidthMachine.start 1 a) v) ini := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [widenView];cases k <;> rfl
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next widenLayout Phase.widen (fun _ => .wire .read)
    CapWidthTM2.machine machine (fun _ => rfl) hI h0
  have hWidth : s=owned x [] b [] [] u := by
    funext k
    cases k with
    | stock => have e := congrFun hP CapWidthTM2.Bank.source; rwa [widenView] at e
    | wideScratch => have e := congrFun hP CapWidthTM2.Bank.scratch; rwa [widenView] at e
    | wide =>
      have e := congrFun hP CapWidthTM2.Bank.output
      rw [widenView] at e
      exact e.trans widen
    | count =>
      have e := congrFun hP CapWidthTM2.Bank.count
      rw [widenView] at e
      simp only [CapWidthTM2.bank,bits_length,a] at e
      exact e
    | inner k => cases k <;> exact hF _ (by intro j;cases j <;> decide)
    | _ => exact hF _ (by intro j;cases j <;> decide)
  rw [hWidth] at hS
  obtain ⟨j,hj,e,hJ⟩ := SqrtSquareWireTM2.encoded_wire x z
  have h1 : Related wireLayout Phase.wire (fun _ => .divide (.initRead,.done))
      (SqrtSquareWireTM2.active (SqrtSquareWireMachine.start x) z)
      (⟨some (.wire .read),z,owned x [] b [] [] u⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [wireView];cases k <;> rfl
  obtain ⟨g,hG,hQ,hH⟩ := halt_to_next wireLayout Phase.wire (fun _ => .divide (.initRead,.done))
    SqrtSquareWireTM2.machine machine (fun _ => rfl) hJ h1
  obtain ⟨k,hk,p,hK⟩ := DivisionTM2.encoded_division w R d hR hd hp e
  have h2 : Related divideLayout Phase.divide (fun _ => .done)
      (DivisionTM2.active (DivisionMachine.start x.reverse b) e)
      (⟨some (.divide (.initRead,.done)),e,g⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext j;rw [divideView]
    cases j with
    | dividend => have e := congrFun hQ SqrtSquareWireTM2.Bank.reverse; rwa [wireView] at e
    | inner l => cases l <;> exact hH _ (by intro j;cases j <;> decide)
    | _ => exact hH _ (by intro j;cases j <;> decide)
  obtain ⟨f,hT,hX,hY⟩ := halt_to_next divideLayout Phase.divide (fun _ => .done)
    DivisionTM2.machine machine (fun _ => rfl) hK h2
  have hResult : f=owned x [] b q r u := by
    funext k
    cases k with
    | cap =>
      have e := congrFun hQ SqrtSquareWireTM2.Bank.source
      rw [wireView] at e
      exact (hY _ (by intro k;cases k <;> decide +revert)).trans e
    | capScratch =>
      have e := congrFun hQ SqrtSquareWireTM2.Bank.saved
      rw [wireView] at e
      exact (hY _ (by intro k;cases k <;> decide +revert)).trans e
    | stock | count | wideScratch =>
      exact (hY _ (by intro k;cases k <;> decide +revert)).trans (hH _ (by intro k;cases k <;> decide))
    | capRev => have e := congrFun hX DivisionTM2.Bank.dividend; rwa [divideView] at e
    | wide => have e := congrFun hX DivisionTM2.Bank.divisor; rwa [divideView] at e
    | quotient => have e := congrFun hX DivisionTM2.Bank.quotient; rwa [divideView] at e
    | remainder => have e := congrFun hX DivisionTM2.Bank.remainder; rwa [divideView] at e
    | save => have e := congrFun hX DivisionTM2.Bank.saved; rwa [divideView] at e
    | packet => have e := congrFun hX DivisionTM2.Bank.packet; rwa [divideView] at e
    | inner l =>
      have e := congrFun hX (DivisionTM2.Bank.inner l)
      rw [divideView] at e
      cases l <;> exact e
  rw [hResult] at hT
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,p,owned x [] b q r u⟩
      ⟨none,p,owned x [] b q r u⟩ := ticks_one rfl
  have hU := ticks_join hS hG
  have hV := ticks_join hU hT
  refine ⟨_,?_,p,ticks_join hV stop⟩
  rw [show x.length=w from bits_length _ _] at hj
  unfold price
  omega

end Patience.Orders.Query.StartStockQuotientTailTM2
