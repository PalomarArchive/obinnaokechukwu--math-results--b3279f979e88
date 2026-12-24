module
public import Patience.OrdersBimatrixEntrySerialTM2
public import Patience.OrdersBimatrixEntryFinite

/-! # Ordinary polynomial actual binary payoff of the printed extension
For each fixed construction parameter and finite payoff side, one actual
standard ordinary machine evaluates every valid natural addressed entry,
including the two added rows and columns. Its exact output is tied to
the printed payoff pair under a bijective numbering of the actions. -/
@[expose] public section
namespace Patience.Orders.Query.BimatrixEntrySerialTM2
open Turing Turing.TM2to1 Patience.Orders.Binary
open BimatrixEntryTM2 (Bank Alphabet)
open RectangleFinalCoreLayout (Register)

noncomputable instance serialSymbols : ∀ b : RectangleSerialCoreTM2.Bank Bank,Fintype (SerialAlphabet b)
  | none => inferInstanceAs (Fintype (Option Bool))
  | some b => BimatrixEntryTM2.bankSymbols b

theorem ordinary_bimatrix_entry_runtime (A : ℕ) (side : Bool) :
    Finite (Γ' (RectangleSerialCoreTM2.Bank Bank) SerialAlphabet) ∧ Finite Register ∧
    ∃ S, TM1.Supports (tr (machine A side)) S ∧
      ∃ a d : ℕ,1≤d ∧
        (∀ N i j,2≤N → i<N → j<N →
          CorrectOutput A side a d N i j (BimatrixEntryTM2.sourceEntry A N side i j)) ∧
        (∀ n, Function.Bijective (fun i : Fin n ⊕ Bool =>
          (⟨actionIndex i,actionIndex_lt i⟩ : Fin (n+2)))) ∧
        (∀ n (i j : Fin n ⊕ Bool),
          (BimatrixEntryTM2.sourceEntry A (n+2) side (actionIndex i) (actionIndex j):ℝ)=
            (if side then Patience.Bimatrix.colPay (squareMatrix A n 1 1)
              else Patience.Bimatrix.rowPay (squareMatrix A n 1 1)) i j) := by
  obtain ⟨S,hS⟩ := BimatrixEntryTM2.serial_finite_support A side
  obtain ⟨a,d,hd,hPoly⟩ := price_polynomial A
  refine ⟨inferInstance,BimatrixEntryTM2.register_finite,S,hS,a,d,hd,
    fun N i j hN hi hj=>encoded_polynomial A a d N i j side hN hi hj hd hPoly,
    actionIndex_bijective,?_⟩
  intro n i j
  cases side
  · exact row_entry A n i j
  · exact col_entry A n i j

end Patience.Orders.Query.BimatrixEntrySerialTM2
