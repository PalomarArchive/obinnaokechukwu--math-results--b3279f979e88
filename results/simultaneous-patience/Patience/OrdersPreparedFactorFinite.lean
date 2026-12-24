module
public import Patience.OrdersFactorAnswerCleanTM2
public import Patience.OrdersFullFieldCleanFinite
public import Patience.OrdersPreparedHeadInputsTM2

/-! Actual finite typed alphabets and control dictionaries of the prepared
head and charged factor evaluator. The existing source machines remain
unchanged; subsequent linked controllers may alias these very owners. -/
@[expose] public section
namespace Patience.Orders.Query
open Turing Turing.TM2to1 Patience.Orders.FieldSearch Patience.Orders.Binary
open CountedStackCompiler

namespace PaleyAddressDecodeTM2
noncomputable instance bankSymbols : ∀ b : Bank,Fintype (Alphabet b)
  | .input | .div _ => inferInstanceAs (Fintype Bool)
  | .count => inferInstanceAs (Fintype Unit)
  | .work | .out => Fintype.ofFinite K
end PaleyAddressDecodeTM2

namespace DecodedPaleyInputsTM2
noncomputable instance bankSymbols : ∀ b : Bank,Fintype (Alphabet b)
  | .fan _ => inferInstanceAs (Fintype Unit)
  | .decoder _ b => PaleyAddressDecodeTM2.bankSymbols b
end DecodedPaleyInputsTM2

namespace FactorDispatchInputsTM2
noncomputable instance bankSymbols : ∀ b : Bank,Fintype (Alphabet b)
  | .degree => inferInstanceAs (Fintype Unit)
  | .decode b => DecodedPaleyInputsTM2.bankSymbols b
  | .left | .right | .fixedOut => inferInstanceAs (Fintype Bool)
instance phaseInitial : Inhabited Phase := ⟨.invalid⟩
end FactorDispatchInputsTM2

namespace PreparedHeadInputsTM2
noncomputable instance symbolFintype : Fintype Symbol := Fintype.ofFinite _
noncomputable instance bankSymbols : ∀ b : Bank,Fintype (Alphabet b)
  | .source => symbolFintype
  | .degree => inferInstanceAs (Fintype Unit)
  | .radix _ => inferInstanceAs (Fintype Bool)
instance phaseInitial : Inhabited Phase := ⟨.parse .readTag⟩
theorem initial_bound (s : List Symbol) (x y : List Bool) (v : TensorStreamTM2.Register) :
    Bounded (start s x y v).stk (max s.length (max x.length y.length)) := by
  intro b
  cases b with
  | source => exact Nat.le_max_left _ _
  | degree => exact Nat.zero_le _
  | radix b =>
    cases b with
    | raw l =>
      cases l
      · exact (Nat.le_max_right x.length y.length).trans (Nat.le_max_right _ _)
      · exact (Nat.le_max_left x.length y.length).trans (Nat.le_max_right _ _)
    | payload l => cases l <;> exact Nat.zero_le _
    | div l b => cases l <;> cases b <;> first | exact Nat.zero_le _ | (rename_i b;cases b <;> exact Nat.zero_le _)
    | divisor | work => exact Nat.zero_le _
end PreparedHeadInputsTM2

namespace FactorEvalTM2
noncomputable instance bankSymbols : ∀ b : Bank,Fintype (Alphabet b)
  | .prep b => FactorDispatchInputsTM2.bankSymbols b
  | .field b => FullFieldTM2.bankSymbols b
  | .out => inferInstanceAs (Fintype Bool)
instance phaseInitial : Inhabited Phase := ⟨.invalid⟩
noncomputable section
deriving instance Fintype for Phase
end
end FactorEvalTM2

namespace FactorAnswerCleanTM2
noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite _
instance phaseInitial : Inhabited Phase := ⟨.inl .invalid⟩
end FactorAnswerCleanTM2

private theorem all_stmt_support {B L R : Type} [Fintype L] {Γ : B→Type}
    (q : TM2.Stmt Γ L R) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ h | peek _ _ _ h | pop _ _ _ h | load _ _ h => exact h
  | branch _ _ _ h h' => exact ⟨h,h'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

namespace PreparedHeadInputsTM2
theorem register_finite : Finite Register := inferInstance
theorem register_inhabited : Nonempty Register := ⟨default⟩
theorem phase_finite : Finite Phase := inferInstance
theorem bank_finite : Finite Bank := inferInstance
theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  exact ⟨_,tr_supports machine ⟨Finset.mem_univ _,fun q _=>all_stmt_support (machine q)⟩⟩
end PreparedHeadInputsTM2

namespace FactorEvalTM2
theorem register_finite : Finite Register := inferInstance
theorem register_inhabited : Nonempty Register := ⟨default⟩
theorem phase_finite : Finite Phase := inferInstance
theorem bank_finite : Finite Bank := inferInstance
theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  exact ⟨_,tr_supports machine ⟨Finset.mem_univ _,fun q _=>all_stmt_support (machine q)⟩⟩
end FactorEvalTM2

namespace FactorAnswerCleanTM2
theorem register_finite : Finite Register := inferInstance
theorem register_inhabited : Nonempty Register := ⟨default⟩
theorem phase_finite : Finite Phase := inferInstance
theorem bank_finite : Finite Bank := inferInstance
theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  exact ⟨_,tr_supports machine ⟨Finset.mem_univ _,fun q _=>all_stmt_support (machine q)⟩⟩
end FactorAnswerCleanTM2
end Patience.Orders.Query
