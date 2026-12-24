module
public import Patience.OrdersSpanPacketTM2
public import Patience.OrdersConditionalTM1
public import Patience.OrdersStackBankDrain
public import Patience.OrdersRecipeTestStockMachine

/-! # Exact original stock test tail after computed reserve
Form the original interleaved conditional packet, load its true physical
fit bit, and retire both residual words with TM2. No alternative
preserved-only comparator is substituted for the source conditional. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeStockTestTailTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | cap | reserve | saveL | saveR | rev | packet | original | diff | selected
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Register := ConditionalTM2.Register
abbrev Stacks := Bank → List Bool

inductive Phase
  | packet (q : SpanPacketTM2.Phase)
  | reset
  | borrow (q : ConditionalTM2.Phase)
  | flag
  | clearReserve (a : Bool)
  | clearSelected (a : Bool)
  | done (a : Bool)

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def packetSlot : SpanPacketTM2.Bank → Bank
  | .left => .cap | .right => .reserve | .saveL => .saveL | .saveR => .saveR
  | .reversed => .rev | .packet => .packet

def borrowSlot : ConditionalTM2.Bank → Bank
  | .input => .packet | .original => .original | .difference => .diff | .output => .selected

def packetLayout : Layout SpanPacketTM2.Alphabet Alphabet :=
  ⟨⟨packetSlot,by intro k l h; cases k <;> cases l <;> simp_all [packetSlot]⟩,
    fun _ => Equiv.refl Bool⟩

def borrowLayout : Layout ConditionalTM2.Alphabet Alphabet :=
  ⟨⟨borrowSlot,by intro k l h; cases k <;> cases l <;> simp_all [borrowSlot]⟩,
    fun _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .packet q => relocate packetLayout Phase.packet (fun _ => .reset) (SpanPacketTM2.machine q)
  | .reset => .load (fun _ => none) (.goto (fun _ => .borrow (.left false)))
  | .borrow q => relocate borrowLayout Phase.borrow (fun _ => .flag) (ConditionalTM2.machine q)
  | .flag => .pop .selected (fun _ x => x) (.goto (fun r => .clearReserve (r.getD false)))
  | .clearReserve a => StackBankDrain.loop .reserve (.clearReserve a) (.clearSelected a)
  | .clearSelected a => StackBankDrain.loop .selected (.clearSelected a) (.done a)
  | .done a => .load (fun _ => some a) .halt

def owned (x y p s : List Bool) : Stacks
  | .cap => x | .reserve => y | .packet => p | .selected => s | _ => []

def initial (x y : List Bool) (r : Register) : Cfg :=
  ⟨some (.packet ⟨.left,false⟩),r,owned x y [] []⟩

def price (w : ℕ) := 23*w+15

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | packet q => rw [machine,relocate_calls]; exact SpanPacketTM2.stack_calls q
  | borrow q => rw [machine,relocate_calls]; exact ConditionalTM1.stack_calls q
  | clearReserve | clearSelected => rw [machine,StackBankDrain.stack_calls]
  | flag => exact le_rfl
  | reset | done => exact Nat.zero_le _

private theorem packetView (s : Stacks) (k : SpanPacketTM2.Bank) :
    project packetLayout s k=s (packetSlot k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem borrowView (s : Stacks) (k : ConditionalTM2.Bank) :
    project borrowLayout s k=s (borrowSlot k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

theorem encoded_trial_tail {w R n : ℕ} (hR : R<2^w) (hn : stock n<2^w) (v : Register) :
    ∃ k≤price w,
      Ticks (TM2.step machine) k (initial (bits w R) (bits w (stock n)) v)
        ⟨none,some (decide (stock n≤R)),owned (bits w R) [] [] []⟩ := by
  let x := bits w R
  let y := bits w (stock n)
  let p := ConditionalMachine.interleave x y
  let a := decide (stock n≤R)
  let z := bits w (if R<stock n then R else R-stock n)
  have he : x.length=y.length := by simp [x,y,bits_length]
  obtain ⟨i,hi,r,hI⟩ := SpanPacketTM2.encoded_packet false x y he v
  simp only [Bool.false_eq_true,ite_false,List.replicate_zero,List.append_nil] at hI hi
  have h0 : Related packetLayout Phase.packet (fun _ => .reset)
      (SpanPacketTM2.active (SpanPacketMachine.start false x y) v) (initial x y v) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [packetView];cases k <;> rfl
  obtain ⟨f,hF,hQ,hG⟩ := halt_to_next packetLayout Phase.packet (fun _ => .reset)
    SpanPacketTM2.machine machine (fun _ => rfl) hI h0
  have hfrm : f=owned x y p [] := by
    funext k
    cases k with
    | cap => have e := congrFun hQ SpanPacketTM2.Bank.left; rwa [packetView] at e
    | reserve => have e := congrFun hQ SpanPacketTM2.Bank.right; rwa [packetView] at e
    | saveL => have e := congrFun hQ SpanPacketTM2.Bank.saveL; rwa [packetView] at e
    | saveR => have e := congrFun hQ SpanPacketTM2.Bank.saveR; rwa [packetView] at e
    | rev => have e := congrFun hQ SpanPacketTM2.Bank.reversed; rwa [packetView] at e
    | packet => have e := congrFun hQ SpanPacketTM2.Bank.packet; rwa [packetView] at e
    | _ => exact hG _ (by intro k;cases k <;> decide)
  rw [hfrm] at hF
  have rst : Ticks (TM2.step machine) 1 ⟨some .reset,r,owned x y p []⟩
      ⟨some (.borrow (.left false)),none,owned x y p []⟩ := ticks_one rfl
  obtain ⟨j,hj,s,hJ⟩ := ConditionalTM2.encoded_conditional w R (stock n) hR hn
  have h1 : Related borrowLayout Phase.borrow (fun _ => .flag)
      (ConditionalTM2.input p) (⟨some (.borrow (.left false)),none,owned x y p []⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [borrowView];cases k <;> rfl
  obtain ⟨m,hM,hL,hN⟩ := halt_to_next borrowLayout Phase.borrow (fun _ => .flag)
    ConditionalTM2.machine machine (fun _ => rfl) hJ h1
  have hOwned : m=owned x y [] (a::z) := by
    funext k
    cases k with
    | packet => have e := congrFun hL ConditionalTM2.Bank.input; rwa [borrowView] at e
    | original => have e := congrFun hL ConditionalTM2.Bank.original; rwa [borrowView] at e
    | diff => have e := congrFun hL ConditionalTM2.Bank.difference; rwa [borrowView] at e
    | selected => have e := congrFun hL ConditionalTM2.Bank.output; rwa [borrowView] at e
    | _ => exact hN _ (by intro k;cases k <;> decide)
  rw [hOwned] at hM
  have flag : Ticks (TM2.step machine) 1 ⟨some .flag,s,owned x y [] (a::z)⟩
      ⟨some (.clearReserve a),some a,owned x y [] z⟩ := by
    apply ticks_one
    simp only [TM2.step,machine,TM2.stepAux,Option.some.injEq]
    congr 1;funext k;cases k <;> rfl
  have clean₁ : Ticks (TM2.step machine) (w+1) ⟨some (.clearReserve a),some a,owned x y [] z⟩
      ⟨some (.clearSelected a),none,owned x [] [] z⟩ := by
    have e := StackBankDrain.full_frame machine .reserve (.clearReserve a) (.clearSelected a)
      rfl (s := owned x y [] z) (f := owned x [] [] z) (some a) rfl
      (by intro k hne;cases k <;> first | rfl | exact False.elim (hne rfl))
    simpa only [owned,y,bits_length] using e
  have clean₂ : Ticks (TM2.step machine) (w+1) ⟨some (.clearSelected a),none,owned x [] [] z⟩
      ⟨some (.done a),none,owned x [] [] []⟩ := by
    have e := StackBankDrain.full_frame machine .selected (.clearSelected a) (.done a)
      rfl (s := owned x [] [] z) (f := owned x [] [] []) none rfl
      (by intro k hne;cases k <;> first | rfl | exact False.elim (hne rfl))
    simpa only [owned,z,bits_length] using e
  have stop : Ticks (TM2.step machine) 1 ⟨some (.done a),none,owned x [] [] []⟩
      ⟨none,some a,owned x [] [] []⟩ := ticks_one rfl
  have hA := ticks_join hF rst
  have hB := ticks_join hA hM
  have hC := ticks_join hB flag
  have hD := ticks_join hC clean₁
  have hE := ticks_join hD clean₂
  refine ⟨_,?_,ticks_join hE stop⟩
  rw [show x.length=w from bits_length _ _] at hi
  unfold price
  simp only [SpanPacketMachine.price,Bool.false_eq_true,ite_false] at hi
  omega

end Patience.Orders.Query.RecipeStockTestTailTM2
