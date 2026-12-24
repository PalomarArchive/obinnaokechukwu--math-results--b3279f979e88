module
public import Patience.OrdersRectangleFinalSerialTM2
public import Patience.OrdersRectangleFinalCoreFinite
public import Patience.OrdersFinalClockPolynomial

/-! # Fixed-parameter polynomial actual ordinary bit-machine payoff

For each fixed construction parameter A the same finite supported
ordinary tape machine begins with the canonical six-field binary input,
halts with the exact payoff in its designated output track, and the
charged readout costs are bounded by a polynomial in total input length.
The core clock is proved, not assumed. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleFinalSerialTM2
open Turing Turing.TM2to1 RectangleFinalCoreLayout

noncomputable instance serialSymbols : ∀ b : RectangleSerialCoreTM2.Bank Bank,Fintype (SerialAlphabet b)
  | none => inferInstanceAs (Fintype (Option Bool))
  | some b => symbols b

theorem ordinary_bit_runtime (A : ℕ) :
    Finite (Γ' (RectangleSerialCoreTM2.Bank Bank) SerialAlphabet) ∧ Finite Register ∧
    ∃ S, TM1.Supports (tr (machine A)) S ∧
      ∃ a d : ℕ, 1≤d ∧ ∀ m n rank q i j : ℕ,
        0<rank → CorrectOutput A a d m n rank q i j := by
  obtain ⟨S,hS⟩ := RectangleFinalCoreTM2.serial_finite_support A
  obtain ⟨a,d,hd,hPoly⟩ := FinalClockPolynomial.core_exact A
  exact ⟨inferInstance,RectangleFinalCoreTM2.register_finite,S,hS,a,d,hd,fun m n rank q i j hp =>
    encoded_polynomial A a d m n rank q i j hp hd hPoly⟩

end Patience.Orders.Query.RectangleFinalSerialTM2
