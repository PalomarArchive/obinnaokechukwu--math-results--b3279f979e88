module
public import Patience.OrdersRectangleSerialCoreCost

/-! # Read the actual final tape's designated output track

Each tape cell carries a fixed finite product of bank symbols. Reading
only the serial track is a fixed-alphabet projection, not another
arithmetic computation. A separate finite read-only control traverses
the output once, stopping at its first vacant track cell. The precise
physical cells visited are the reverse of the final serial stack. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleSerialCoreTM2
open Turing Turing.TM2to1 Function Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedTapeShuttle (TapeCfg)
variable {B C O : Type} {Γ : B → Type}
abbrev TapeSymbol (Γ : B → Type) := Γ' (Bank B) (Alphabet Γ)
abbrev ReadCfg (Γ : B → Type) := TM1.Cfg (TapeSymbol Γ) Unit Unit

def readMachine : Unit → TM1.Stmt (TapeSymbol Γ) Unit Unit :=
  fun _ => .branch (fun a _ => (a.2 none).isSome)
    (.move .right (.goto (fun _ _ => ()))) .halt

def readCfg (t : Tape (TapeSymbol Γ)) (i : ℕ) : ReadCfg Γ :=
  ⟨some (),(),(Tape.move Dir.right)^[i] t⟩

theorem final_tape_read (s : Stacks Γ) (y : TapeCfg (Alphabet Γ) (Phase C O) Register)
    (xs : List Bool) (h : TrCfg ⟨none,none,s⟩ y)
    (hs : s none=RectangleSerialFieldTM2.serial xs) :
    (∀ i : ℕ, (((Tape.move Dir.right)^[i] y.Tape).head.2 none)=
       (RectangleSerialFieldTM2.serial xs).reverse[i]?) ∧
    ∃ z : ReadCfg Γ, z.l=none ∧
      Ticks (TM1.step readMachine) (xs.length+2) (readCfg y.Tape 0) z := by
  cases h with
  | mk L hL =>
    have hc (i : ℕ) : (((Tape.move Dir.right)^[i] (Tape.mk' ∅ (addBottom L))).head.2 none)=
       (RectangleSerialFieldTM2.serial xs).reverse[i]? := by
      rw [Tape.move_right_n_head,Tape.mk'_nth_nat,addBottom_nth_snd,stk_nth_val _ (hL none),hs]
    refine ⟨hc,?_⟩
    let t : Tape (TapeSymbol Γ) := Tape.mk' ∅ (addBottom L)
    let n := (RectangleSerialFieldTM2.serial xs).length
    have hlen : n=xs.length+1 := by simp [n,RectangleSerialFieldTM2.serial]
    have go (i : ℕ) (hi:i≤n) :
        Ticks (TM1.step readMachine) i (readCfg t 0) (readCfg t i) := by
      induction i with
      | zero => exact .nil _
      | succ i ih =>
        have hi' : i<(RectangleSerialFieldTM2.serial xs).reverse.length := by
          rw [List.length_reverse]; exact hi
        have hstep : TM1.step readMachine (readCfg t i)=some (readCfg t (i+1)) := by
          unfold readCfg readMachine
          rw [iterate_succ_apply']
          simp only [TM1.step,TM1.stepAux]
          rw [hc i,List.getElem?_eq_getElem hi']
          rfl
        exact ticks_join (ih (by omega)) (ticks_one hstep)
    have stop : TM1.step readMachine (readCfg t n)=some ⟨none,(),(Tape.move Dir.right)^[n] t⟩ := by
      unfold readCfg readMachine
      simp only [TM1.step,TM1.stepAux]
      rw [hc n,List.getElem?_eq_none (by rw [List.length_reverse])]
      rfl
    refine ⟨⟨none,(),(Tape.move Dir.right)^[n] t⟩,rfl,?_⟩
    have H := ticks_join (go n le_rfl) (ticks_one stop)
    have hclock : n+1=xs.length+2 := by omega
    exact hclock ▸ H

end Patience.Orders.Query.RectangleSerialCoreTM2
