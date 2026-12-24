module
public import Patience.OrdersRectangleSerialCoreCost
public import Patience.OrdersRectanglePayoffHeadTM2

/-! # Concrete shared-head raw input embedding and simple serial payoff
Actual head simple branch is already a complete raw calculation. This
instantiates the generic finite stack/tape wrapper with its true six
raw owners and its literal small terminal halt. The larger branch is
not advertised here; it is handled by the complete rectangle controller. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePayoffHeadSerialTM2
open Turing Turing.TM2to1 Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open RectangleSerialCoreTM2 (RawLayout outputWord finalStacks)
abbrev B := RectanglePayoffHeadTM2.Bank
abbrev Γ := RectanglePayoffHeadTM2.Alphabet
abbrev P := RectanglePayoffHeadTM2.Phase
abbrev Register := Option Bool

def rawLayout : RawLayout Γ :=
  ⟨⟨RectanglePreparedGeometryTM2.simpleBank,by intro x y h;cases h;rfl⟩,fun _=>Equiv.refl Bool⟩
def start : P := .head (.raw (.raw (.raw (.front (.choose,.left false)))))
def outBank (b : Bool) : B := RectanglePreparedGeometryTM2.outputBank b
def outSymbols (b : Bool) : Γ (outBank b) ≃ Bool := Equiv.refl Bool
def outputMode : P → Option Bool
  | .small b => some b
  | _ => none

theorem raw_project (w m n rank q i j : ℕ) (v : Register) :
    project rawLayout (RectanglePayoffHeadTM2.input w m n rank q i j v).stk=
      (RectangleRawSimpleTM2.rawInput w m n rank q i j v).stk := by
  funext k
  change List.map id _=_
  exact List.map_id _

theorem raw_frame (w m n rank q i j : ℕ) (v : Register) (b : B)
    (h : ∀ k,b≠rawLayout.slot k) :
    (RectanglePayoffHeadTM2.input w m n rank q i j v).stk b=[] := by
  rcases b with (k|(k|k))
  · cases k with
    | raw k =>
      cases k with
      | raw k => exact False.elim (h k rfl)
      | cap k => rfl
    | prep k => rfl
  · cases k with
    | raw k => cases k <;> rfl
    | numbered k => rfl
  · rfl

abbrev Alphabet := RectangleSerialCoreTM2.Alphabet Γ
abbrev Phase := RectangleSerialCoreTM2.Phase P Bool
abbrev Cfg := RectangleSerialCoreTM2.Cfg Γ P Bool

def machine (A : ℕ) := RectangleSerialCoreTM2.machine outBank outSymbols rawLayout start
  (RectanglePayoffHeadTM2.machine A) outputMode

theorem encoded_simple_one_tape (A m n rank q i j : ℕ)
    (hs : (¬ i < min m n) ∨ (¬ j < min m n) ∨ (¬ (23≤min m n-rank+1))) :
    let w := RectangleSerialInputTM2.commonWidth m n rank q i j
    let T := RectanglePayoffHeadTM2.price A w
    let M := max (A+1) 14
    ∃ y : TapeCfg Alphabet Phase Register,∃ ticks≤RectangleSerialCoreTM2.tapeClock w T M,
      ∃ b s,TrCfg ⟨none,none,finalStacks outBank outSymbols b s⟩ y ∧
      Ticks (TM1.step (tr (machine A))) ticks
        (RectangleSerialCoreTM2.tapeInput (Γ:=Γ) (C:=P) (O:=Bool) m n rank q i j) y ∧
      finalStacks outBank outSymbols b s none=RectangleSerialFieldTM2.serial (bits w (rectPayoff A m n rank q i j)) := by
  intro w T M
  have fits := RectangleSerialInputTM2.all_fit m n rank q i j
  have hm : m<2^w := fits m (by simp)
  have hn : n<2^w := fits n (by simp)
  have hk : rank<2^w := fits rank (by simp)
  have hi : i<2^w := fits i (by simp)
  have hj : j<2^w := fits j (by simp)
  obtain ⟨k,hk',r,b,s,h,ho⟩ := RectanglePayoffHeadTM2.encoded_small (A:=A) hm hn hk hi hj hs none
  obtain ⟨y,l,hl,hy,hY⟩ := RectangleSerialCoreTM2.encoded_full_one_tape
    outBank outSymbols rawLayout start (RectanglePayoffHeadTM2.machine A) outputMode
    w m n rank q i j k T M (RectanglePayoffHeadTM2.input w m n rank q i j none).stk s
    (.small b) r r b (raw_project w m n rank q i j none) (raw_frame w m n rank q i j none)
    h rfl rfl hk' (RectanglePayoffHeadTM2.stack_calls A)
  refine ⟨y,l,hl,b,s,hy,hY,?_⟩
  have hw : outputWord outBank outSymbols b s=bits w (rectPayoff A m n rank q i j) := by
    change List.map id _=_
    rw [List.map_id_fun]
    exact ho
  exact congrArg RectangleSerialFieldTM2.serial hw

end Patience.Orders.Query.RectanglePayoffHeadSerialTM2
