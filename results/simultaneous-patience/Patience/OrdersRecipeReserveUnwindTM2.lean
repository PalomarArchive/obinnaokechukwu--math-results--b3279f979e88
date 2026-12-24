module
public import Patience.OrdersRecipeReserveReturnTM2
public import Patience.OrdersSqrtSquareWireTM2
public import Patience.OrdersMultiplicationTM2
public import Patience.OrdersRecipeReserveUnwindReset

/-! # Standard physical unwind of one original reserve level
Pop the actual ternary pending frame, compose the restored source wire
and multiplier, then physically drain each expired operand. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeReserveUnwindTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | stack | left | right | wireSave | rev | out | mulSave | packet | inner (k : AdditionTM2.Bank)
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .stack => Option Bool
  | _ => Bool

abbrev Register := MultiplicationTM2.Register
abbrev Stacks := ∀ k : Bank, List (Alphabet k)

inductive Phase
  | frame (q : RecipeReserveReturnStack.Phase)
  | wire (q : SqrtSquareWireTM2.Phase)
  | mul (q : MultiplicationTM2.Phase)
  | left | right | done

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def frameSlot : RecipeReserveReturnTM2.Bank → Bank
  | .word => .left
  | .stack => .stack

def wireSlot : SqrtSquareWireTM2.Bank → Bank
  | .source => .left
  | .saved => .wireSave
  | .reverse => .rev

def mulSlot : MultiplicationTM2.Bank → Bank
  | .multiplier => .rev
  | .factor => .right
  | .accumulator => .out
  | .saved => .mulSave
  | .packet => .packet
  | .inner k => .inner k

def frameLayout : Layout RecipeReserveReturnTM2.Alphabet Alphabet :=
  ⟨⟨frameSlot,by intro x y h; cases x <;> cases y <;> simp_all [frameSlot]⟩,
    fun k => match k with | .word => Equiv.refl Bool | .stack => Equiv.refl (Option Bool)⟩

def wireLayout : Layout SqrtSquareWireTM2.Alphabet Alphabet :=
  ⟨⟨wireSlot,by intro x y h; cases x <;> cases y <;> simp_all [wireSlot]⟩,
    fun k => match k with | .source | .saved | .reverse => Equiv.refl Bool⟩

def mulLayout : Layout MultiplicationTM2.Alphabet Alphabet :=
  ⟨⟨mulSlot,by intro x y h; cases x <;> cases y <;> simp_all [mulSlot]⟩,
    fun k => match k with
      | .multiplier | .factor | .accumulator | .saved | .packet | .inner _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .frame q => relocate frameLayout Phase.frame (fun _ => .wire .read) (RecipeReserveReturnTM2.machine q)
  | .wire q => relocate wireLayout Phase.wire (fun _ => .mul (.initRead,.done)) (SqrtSquareWireTM2.machine q)
  | .mul q => relocate mulLayout Phase.mul (fun _ => .left) (MultiplicationTM2.machine q)
  | .left => .pop .left (fun _ x => x) (.goto (fun | some _ => .left | none => .right))
  | .right => .pop .right (fun _ x => x) (.goto (fun | some _ => .right | none => .done))
  | .done => .halt

def owned (a b out : List Bool) (tail : List (Option Bool)) : Stacks
  | .stack => tail
  | .left => a
  | .right => b
  | .out => out
  | .wireSave | .rev | .mulSave | .packet | .inner _ => []

def input (right : List Bool) (tail : List (Option Bool)) (r : Register) : Cfg :=
  ⟨some (.frame .readStack),r,owned [] right [] tail⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | frame q => rw [machine,relocate_calls]; exact RecipeReserveReturnTM2.stack_calls q
  | wire q => rw [machine,relocate_calls]; exact SqrtSquareWireTM2.stack_calls q
  | mul q => rw [machine,relocate_calls]; exact MultiplicationTM2.stack_calls q
  | left | right => exact le_rfl
  | done => exact Nat.zero_le _

private theorem drain_right (b out : List Bool) (tail : List (Option Bool)) (r : Register) :
    Ticks (TM2.step machine) (b.length+2) ⟨some .right,r,owned [] b out tail⟩
      ⟨none,none,owned [] [] out tail⟩ := by
  induction b generalizing r with
  | nil =>
    have step : TM2.step machine ⟨some .right,r,owned [] [] out tail⟩=
        some ⟨some .done,none,owned [] [] out tail⟩ := by
      simp only [TM2.step,machine,TM2.stepAux,Option.some.injEq]
      congr 1;funext k; cases k <;> rfl
    exact .cons step (ticks_one rfl)
  | cons x b ih =>
    have step : TM2.step machine ⟨some .right,r,owned [] (x::b) out tail⟩=
        some ⟨some .right,some x,owned [] b out tail⟩ := by
      simp only [TM2.step,machine,TM2.stepAux,Option.some.injEq]
      congr 1;funext k; cases k <;> rfl
    exact .cons step (ih (some x))

theorem drain (a b out : List Bool) (tail : List (Option Bool)) (r : Register) :
    Ticks (TM2.step machine) (b.length+2+1+a.length) ⟨some .left,r,owned a b out tail⟩
      ⟨none,none,owned [] [] out tail⟩ := by
  induction a generalizing r with
  | nil =>
    have step : TM2.step machine ⟨some .left,r,owned [] b out tail⟩=
        some ⟨some .right,none,owned [] b out tail⟩ := by
      simp only [TM2.step,machine,TM2.stepAux,Option.some.injEq]
      congr 1;funext k; cases k <;> rfl
    exact .cons step (drain_right b out tail none)
  | cons x a ih =>
    have step : TM2.step machine ⟨some .left,r,owned (x::a) b out tail⟩=
        some ⟨some .left,some x,owned a b out tail⟩ := by
      simp only [TM2.step,machine,TM2.stepAux,Option.some.injEq]
      congr 1;funext k; cases k <;> rfl
    exact .cons step (ih (some x))

private def frameBank (s : Stacks) : ∀ k : RecipeReserveReturnTM2.Bank, List (RecipeReserveReturnTM2.Alphabet k)
  | .word => s .left
  | .stack => s .stack

private theorem frameView (s : Stacks) (k : RecipeReserveReturnTM2.Bank) :
    project frameLayout s k=frameBank s k := by
  cases k <;> (change List.map id _=_; rw [List.map_id_fun];rfl)

private def wireBank (s : Stacks) : ∀ k : SqrtSquareWireTM2.Bank, List (SqrtSquareWireTM2.Alphabet k)
  | .source => s .left
  | .saved => s .wireSave
  | .reverse => s .rev

private theorem wireView (s : Stacks) (k : SqrtSquareWireTM2.Bank) :
    project wireLayout s k=wireBank s k := by
  cases k <;> (change List.map id _=_; rw [List.map_id_fun];rfl)

private def mulBank (s : Stacks) : ∀ k : MultiplicationTM2.Bank, List (MultiplicationTM2.Alphabet k)
  | .multiplier => s .rev
  | .factor => s .right
  | .accumulator => s .out
  | .saved => s .mulSave
  | .packet => s .packet
  | .inner k => s (.inner k)

private theorem mulView (s : Stacks) (k : MultiplicationTM2.Bank) :
    project mulLayout s k=mulBank s k := by
  cases k <;> (change List.map id _=_; rw [List.map_id_fun];rfl)

def price (w : ℕ) := 20*w^2+26*w+12

theorem encoded_unwind {w x y : ℕ} (hx : x<2^w) (hy : y<2^w) (hxy : x*y<2^w)
    (tail : List (Option Bool)) (r : Register) :
    ∃ n≤price w, Ticks (TM2.step machine) n
      (input (bits w y) (RecipeReserveReturnStack.frame (bits w x) tail) r)
      ⟨none,none,owned [] [] (bits w (x*y)) tail⟩ := by
  let a := bits w x
  let b := bits w y
  let out := bits w (x*y)
  let full := RecipeReserveReturnStack.frame a tail
  let ini := input b full r
  obtain ⟨i,hi,v,hI⟩ := RecipeReserveReturnTM2.encoded_pop a tail r
  have h0 : Related frameLayout Phase.frame (fun _ => .wire .read)
      (RecipeReserveReturnTM2.active ⟨.readStack,[],full⟩ r) ini := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [frameView];cases k <;> rfl
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next frameLayout Phase.frame (fun _ => .wire .read)
    RecipeReserveReturnTM2.machine machine (fun _ => rfl) hI h0
  have hl : s .left=a := by
    have e := congrFun hP RecipeReserveReturnTM2.Bank.word
    rwa [frameView] at e
  have ht : s .stack=tail := by
    have e := congrFun hP RecipeReserveReturnTM2.Bank.stack
    rwa [frameView] at e
  have hf (k : Bank) (h : k≠.left ∧ k≠.stack) : s k=ini.stk k := by
    apply hF; intro j;cases j <;> first | exact h.1 | exact h.2
  obtain ⟨j,hj,u,hJ⟩ := SqrtSquareWireTM2.encoded_wire a v
  have h1 : Related wireLayout Phase.wire (fun _ => .mul (.initRead,.done))
      (SqrtSquareWireTM2.active (SqrtSquareWireMachine.start a) v)
      (⟨some (.wire .read),v,s⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [wireView]
    cases k with
    | source => exact hl
    | saved | reverse => exact hf _ (by decide)
  obtain ⟨t,hT,hQ,hG⟩ := halt_to_next wireLayout Phase.wire (fun _ => .mul (.initRead,.done))
    SqrtSquareWireTM2.machine machine (fun _ => rfl) hJ h1
  have hLeft : t .left=a := by
    have e := congrFun hQ SqrtSquareWireTM2.Bank.source
    rwa [wireView] at e
  have hRev : t .rev=a.reverse := by
    have e := congrFun hQ SqrtSquareWireTM2.Bank.reverse
    rwa [wireView] at e
  have hSave : t .wireSave=[] := by
    have e := congrFun hQ SqrtSquareWireTM2.Bank.saved
    rwa [wireView] at e
  have hOther (k : Bank) (h : k≠.left ∧ k≠.wireSave ∧ k≠.rev) : t k=s k := by
    apply hG; intro j;cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2
  obtain ⟨k,hk,z,hK⟩ := MultiplicationTM2.encoded_product w x y hx hy hxy u
  have h2 : Related mulLayout Phase.mul (fun _ => .left)
      (MultiplicationTM2.active (MultiplicationMachine.start a.reverse b) u)
      (⟨some (.mul (.initRead,.done)),u,t⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    rw [mulView]
    cases j with
    | multiplier => exact hRev
    | factor => exact (hOther _ (by decide)).trans (hf _ (by decide))
    | inner j => cases j <;> exact (hOther _ (by decide)).trans (hf _ (by decide))
    | _ => exact (hOther _ (by decide)).trans (hf _ (by decide))
  obtain ⟨f,hV,hU,hH⟩ := halt_to_next mulLayout Phase.mul (fun _ => .left)
    MultiplicationTM2.machine machine (fun _ => rfl) hK h2
  have held (j : Bank) (h : ∀ k,j≠mulSlot k) : f j=t j := hH _ h
  have after : f=owned a b out tail := by
    funext j
    cases j with
    | left => exact (held _ (by intro k;cases k <;> decide +revert)).trans hLeft
    | stack =>
      exact (held _ (by intro k;cases k <;> decide +revert)).trans ((hOther _ (by decide)).trans ht)
    | wireSave => exact (held _ (by intro k;cases k <;> decide +revert)).trans hSave
    | right => have e := congrFun hU MultiplicationTM2.Bank.factor; rwa [mulView] at e
    | out => have e := congrFun hU MultiplicationTM2.Bank.accumulator; rwa [mulView] at e
    | rev => have e := congrFun hU MultiplicationTM2.Bank.multiplier; rwa [mulView] at e
    | mulSave => have e := congrFun hU MultiplicationTM2.Bank.saved; rwa [mulView] at e
    | packet => have e := congrFun hU MultiplicationTM2.Bank.packet; rwa [mulView] at e
    | inner j =>
      have e := congrFun hU (MultiplicationTM2.Bank.inner j)
      rw [mulView] at e
      cases j <;> exact e
  rw [after] at hV
  have hA := ticks_join hS hT
  have hB := ticks_join hA hV
  have hD := drain a b out tail z
  have hC := ticks_join hB hD
  refine ⟨_,?_,hC⟩
  simp only [a,b,bits_length] at hi hj ⊢
  unfold price
  omega

end Patience.Orders.Query.RecipeReserveUnwindTM2
