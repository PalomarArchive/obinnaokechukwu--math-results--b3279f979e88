module
public import Patience.OrdersChosenEntryCoreTM2

/-! The direct chosen-order and arbitrary entry core uses actual
finite controls and typed banks. The six-slot serial wrapper can now
invoke the same actual compiler: the three padding words are genuine
zero words in raw owners, not extra encoded mathematical inputs. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenEntryCoreTM2
open Turing Turing.TM2to1 Patience.Orders.Binary StackLinker
open CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)

instance phaseInitial : Inhabited Phase := ⟨start⟩
noncomputable section
deriving instance Fintype for Phase
end

noncomputable instance bankSymbols : ∀ b : Bank,Fintype (Alphabet b)
  | .inl b => ChosenPreparedOneTape.symbols b
  | .inr (.inl b) => by
      cases b with
      | stream => exact PreparedHeadInputsTM2.symbolFintype
      | _ => exact inferInstanceAs (Fintype Bool)
  | .inr (.inr (.inl b)) => PreparedTensorReadTM2.bankSymbols b
  | .inr (.inr (.inr _)) => inferInstanceAs (Fintype Bool)

theorem phase_finite : Finite Phase := inferInstance
theorem bank_finite : Finite Bank := inferInstance
theorem register_finite : Finite Register := inferInstance
theorem register_inhabited : Nonempty Register := ⟨default⟩

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ h | peek _ _ _ h | pop _ _ _ h | load _ _ h => exact h
  | branch _ _ _ h h' => exact ⟨h,h'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support (A : ℕ) : ∃ S, TM1.Supports (tr (machine A)) S :=
  ⟨_,tr_supports (machine A) ⟨Finset.mem_univ _,fun q _=>stmt_support (machine A q)⟩⟩

theorem serial_finite_support (A : ℕ) :
    ∃ S, TM1.Supports (tr (RectangleSerialCoreRegTM2.machine rawReg outBank outSymbols
      rawLayout start (machine A) mode)) S :=
  RectangleSerialCoreRegTM2.finite_support rawReg outBank outSymbols rawLayout start (machine A) mode

theorem initial_bound (u R i j : ℕ) :
    Bounded (input u R i j).stk u := by
  intro b
  by_cases h : ∃ k,b=rawLayout.slot k
  · obtain ⟨k,rfl⟩ := h
    have he := congrFun (raw_project u R i j) k
    have hl := congrArg List.length he
    change (List.map (rawLayout.symbols k).symm ((input u R i j).stk (rawLayout.slot k))).length=_ at hl
    rw [List.length_map] at hl
    rw [hl]
    exact RectangleRawSimpleTM2.rawInput_bound u R 0 0 0 i j none k
  · rw [raw_frame u R i j b (fun k e=>h ⟨k,e⟩)]
    exact Nat.zero_le _

def clock (A u k : ℕ) := k*(1+maxCalls A*(2*(u+k*maxCalls A)+3))
theorem clock_mono (A u : ℕ) {k l : ℕ} (h : k≤l) : clock A u k≤clock A u l := by
  unfold clock
  exact Nat.mul_le_mul h (by gcongr)

theorem exact_tape_trace {A u R i j k : ℕ} {c : Cfg}
    (h : Ticks (TM2.step (machine A)) k (input u R i j) c)
    (a : TapeCfg Alphabet Phase Register) (ha : TrCfg (input u R i j) a) :
    ∃ b : TapeCfg Alphabet Phase Register, ∃ l≤clock A u k,
      TrCfg c b ∧ Ticks (TM1.step (tr (machine A))) l a b :=
  translate_run (machine A) h ha u (maxCalls A) (initial_bound u R i j) (stack_calls A)

end Patience.Orders.Query.ChosenEntryCoreTM2
