module
public import Patience.OrdersRectangleFinalCoreTM2
public import Patience.OrdersRecipeTranscriptFinite

/-! The single final rectangular core uses a fixed finite control and
the actual typed owners of its head, transcript and score. No extra
compiled encodings or word copies are introduced by this dictionary. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleFinalCoreTM2
open Turing Turing.TM2to1 Patience.Orders.Binary
open RectangleFinalCoreLayout StackLinker
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open ConditionalTM2 (Ticks)

instance phaseInitial : Inhabited Phase := ⟨start⟩
noncomputable section
local instance : Fintype Outcome := Fintype.ofFinite _
local instance : Fintype RectangleReceiptScoreTM2.Phase := Fintype.ofFinite _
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

theorem finite_support (A : ℕ) : ∃ S, TM1.Supports (tr (machine A)) S :=
  ⟨_,tr_supports (machine A) ⟨Finset.mem_univ _,fun q _=>stmt_support (machine A q)⟩⟩

theorem serial_finite_support (A : ℕ) :
    ∃ S, TM1.Supports (tr (RectangleSerialCoreRegTM2.machine rawReg outBank outSymbols
      rawLayout start (machine A) mode)) S :=
  RectangleSerialCoreRegTM2.finite_support rawReg outBank outSymbols rawLayout start (machine A) mode

theorem initial_bound (w m n rank q i j : ℕ) :
    Bounded (input w m n rank q i j).stk w := by
  intro b
  by_cases h : ∃ k,b=rawLayout.slot k
  · obtain ⟨k,rfl⟩ := h
    have he := congrFun (raw_project w m n rank q i j) k
    have hl := congrArg List.length he
    change (List.map id ((input w m n rank q i j).stk (rawLayout.slot k))).length=_ at hl
    rw [List.length_map] at hl
    rw [hl]
    exact RectangleRawSimpleTM2.rawInput_bound w m n rank q i j none k
  · rw [raw_frame w m n rank q i j b (fun k e=>h ⟨k,e⟩)]
    exact Nat.zero_le _

def clock (A w k : ℕ) := k*(1+maxCalls A*(2*(w+k*maxCalls A)+3))

theorem clock_mono (A w : ℕ) {k l : ℕ} (h : k≤l) : clock A w k≤clock A w l := by
  unfold clock
  exact Nat.mul_le_mul h (by gcongr)

theorem exact_tape_trace {A w m n rank q i j k : ℕ} {c : Cfg}
    (h : Ticks (TM2.step (machine A)) k (input w m n rank q i j) c)
    (a : TapeCfg Alphabet Phase Register) (ha : TrCfg (input w m n rank q i j) a) :
    ∃ b : TapeCfg Alphabet Phase Register, ∃ l≤clock A w k,
      TrCfg c b ∧ Ticks (TM1.step (tr (machine A))) l a b :=
  translate_run (machine A) h ha w (maxCalls A) (initial_bound w m n rank q i j) (stack_calls A)

end Patience.Orders.Query.RectangleFinalCoreTM2
