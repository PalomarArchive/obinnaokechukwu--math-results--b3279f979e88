module
public import Patience.OrdersBimatrixEntryTM2
public import Patience.OrdersRectangleFinalCoreFinite

/-! The actual bimatrix entry controller aliases the existing rectangle
core bank types and uses only finite Bool exterior banks. This
dictionary does not change the physical classifier, copy, output, or
the rectangle core itself. -/
@[expose] public section
namespace Patience.Orders.Query.BimatrixEntryTM2
open Turing Turing.TM2to1 Patience.Orders.Binary StackLinker
open RectangleFinalCoreLayout (Register rawReg)
open CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)

noncomputable instance bankSymbols : ∀ b : Bank,Fintype (Alphabet b)
  | .core b => RectangleFinalCoreLayout.symbols b
  | .raw _ | .front _ | .prep _ | .emit _ | .result => inferInstanceAs (Fintype Bool)
instance phaseInitial : Inhabited Phase := ⟨start⟩
noncomputable section
local instance : Fintype SpanWordTransformTM2.Phase := Fintype.ofFinite _
deriving instance Fintype for Bank
deriving instance Fintype for Phase
end

theorem phase_finite : Finite Phase := inferInstance
theorem bank_finite : Finite Bank := inferInstance
theorem register_finite : Finite Register := inferInstance
theorem register_inhabited : Nonempty Register := ⟨default⟩

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ h | peek _ _ _ h | pop _ _ _ h | load _ _ h => exact h
  | branch _ _ _ h h' => exact ⟨h,h'⟩
  | goto _ => exact fun _=>Finset.mem_univ _
  | halt => trivial

theorem finite_support (A : ℕ) (side : Bool) : ∃ S, TM1.Supports (tr (machine A side)) S :=
  ⟨_,tr_supports (machine A side) ⟨Finset.mem_univ _,fun q _=>stmt_support (machine A side q)⟩⟩

theorem serial_finite_support (A : ℕ) (side : Bool) :
    ∃ S, TM1.Supports (tr (RectangleSerialCoreRegTM2.machine rawReg outBank outSymbols
      rawLayout start (machine A side) mode)) S :=
  RectangleSerialCoreRegTM2.finite_support rawReg outBank outSymbols rawLayout start (machine A side) mode

theorem initial_bound (w N i j : ℕ) :
    Bounded (input w N i j).stk w := by
  intro b
  by_cases h : ∃ k,b=rawLayout.slot k
  · obtain ⟨k,rfl⟩ := h
    have he := congrFun (raw_project w N i j) k
    have hl := congrArg List.length he
    change (List.map (rawLayout.symbols k).symm ((input w N i j).stk (rawLayout.slot k))).length=_ at hl
    rw [List.length_map] at hl
    rw [hl]
    exact RectangleRawSimpleTM2.rawInput_bound w N 0 0 0 i j none k
  · rw [raw_frame w N i j b (fun k e=>h ⟨k,e⟩)]
    exact Nat.zero_le _

def clock (A w k : ℕ) := k*(1+maxCalls A*(2*(w+k*maxCalls A)+3))
theorem clock_mono (A w : ℕ) {k l : ℕ} (h : k≤l) : clock A w k≤clock A w l := by
  unfold clock
  exact Nat.mul_le_mul h (by gcongr)

theorem exact_tape_trace {A w N i j k : ℕ} {side : Bool} {c : Cfg}
    (h : Ticks (TM2.step (machine A side)) k (input w N i j) c)
    (a : TapeCfg Alphabet Phase Register) (ha : TrCfg (input w N i j) a) :
    ∃ b : TapeCfg Alphabet Phase Register, ∃ l≤clock A w k,
      TrCfg c b ∧ Ticks (TM1.step (tr (machine A side))) l a b :=
  translate_run (machine A side) h ha w (maxCalls A) (initial_bound w N i j) (stack_calls A side)

end Patience.Orders.Query.BimatrixEntryTM2
