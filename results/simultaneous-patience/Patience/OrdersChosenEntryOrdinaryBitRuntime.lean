module
public import Patience.OrdersChosenEntrySerialTM2
public import Patience.OrdersChosenEntryCoreFinite
public import Patience.OrdersDirectEntryClock

/-! # Fixed-parameter actual ordinary Hadamard order and selected entry

For each fixed A one finite supported actual ordinary machine
returns the selected Hadamard order and indicated signed entry,
with a charged physical tape readout and a polynomial bound in
the binary input length of R alone (the indices are in range).
The same theorem includes the query (0,0), so obtaining just the
order does not require advance knowledge of the chosen order. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenEntrySerialTM2
open Turing Turing.TM2to1 Patience.Orders.Binary
open ChosenEntryCoreTM2 (Bank Alphabet Register)

noncomputable instance serialSymbols : ∀ b : RectangleSerialCoreTM2.Bank Bank,Fintype (SerialAlphabet b)
  | none => inferInstanceAs (Fintype (Option Bool))
  | some b => ChosenEntryCoreTM2.bankSymbols b

theorem ordinary_selected_entry_runtime (A : ℕ) :
    Finite (Γ' (RectangleSerialCoreTM2.Bank Bank) SerialAlphabet) ∧ Finite Register ∧
    (∀ R, Matrix.IsHadamard (selectedMatrix A R) ∧
      ∀ i j : Fin (width (recipe A R)), i.val=0 ∨ j.val=0 → selectedMatrix A R i j=1) ∧
    ∃ S, TM1.Supports (tr (machine A)) S ∧
      ∃ a d : ℕ, 1≤d ∧
        (∀ R i j, 0<R → i<width (recipe A R) → j<width (recipe A R) →
          CorrectOutput A a d R i j) ∧
        (∀ R,0<R → CorrectOutput A a d R 0 0) := by
  obtain ⟨S,hS⟩ := ChosenEntryCoreTM2.serial_finite_support A
  obtain ⟨a,d,hd,hPoly⟩ := FinalClockPolynomial.direct_entry_exact A
  have h (R i j : ℕ) (hR : 0<R) (hi : i<width (recipe A R)) (hj : j<width (recipe A R)) :
      CorrectOutput A a d R i j := encoded_polynomial A a d R i j hR hi hj hd hPoly
  exact ⟨inferInstance,ChosenEntryCoreTM2.register_finite,
    fun R=>⟨selected_matrix_good A R,selected_matrix_axes A R⟩,S,hS,a,d,hd,h,
    fun R hR=>h R 0 0 hR (width_pos _) (width_pos _)⟩

end Patience.Orders.Query.ChosenEntrySerialTM2
