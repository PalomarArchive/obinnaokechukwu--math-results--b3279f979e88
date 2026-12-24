module
public import Patience.OrdersFullFieldCleanPolynomial
public import Patience.OrdersRectanglePhysicalSuffixBound

/-! # Actual selected prepared-stream lengths and reader price bounds
All bounds concern the existing prepared encoding and genuine decoder
source prices. The selected recipe may contain many factors, but their
number, unary degree, padded record widths and decoder clock are
polynomial in the binary width of the original order cap. -/
@[expose] public section
namespace Patience.Orders.Query.PreparedReaderPolynomial
open Patience.Orders.Binary FieldSearch

def cardinal (A u : ℕ) : ℕ := 27*u^(A+1)
def paddedWidth (A u : ℕ) : ℕ := 96*(u^(A+1))^2+u+13
def streamLength (A u : ℕ) : ℕ := u*(cardinal A u+paddedWidth A u+4)
def transferClock (A u : ℕ) : ℕ := 2*cardinal A u+2*(paddedWidth A u+1)+3
def decodeClock (A u : ℕ) : ℕ :=
  let w := paddedWidth A u+1
  let a := cardinal A u
  5*w+3*a+6+a*(22*w^2+45*w+14)

theorem width_and_count {A R u : ℕ} (hR : 0<R) (hfit : R<2^u) :
    W (lastLevel A R+1) R≤paddedWidth A u ∧ (recipe A R).length≤u := by
  obtain ⟨hl,hw⟩ := RectanglePhysicalSuffixBound.width_from_length A R u hR hfit
  exact ⟨hw, (recipe_length A R hR).trans (by unfold inputLength at hl; omega)⟩

theorem factor_degree {A R u : ℕ} (hu : 0<u) (hfit : R<2^u)
    {f : Factor} (hf : f∈recipe A R) :
    (FactorDispatchMachine.degree f).length≤cardinal A u := by
  apply RectanglePhysicalSuffixBound.degree_le
  intro j hj
  subst f
  exact recipe_field_cardinal_width A R u hu hfit hf

theorem prepared_length {A R u : ℕ} (hR : 0<R) (hfit : R<2^u) :
    (TensorStreamMachine.prepared (W (lastLevel A R+1) R) (recipe A R)).length≤streamLength A u := by
  have hu : 0<u := by
    by_contra h
    have hzero : u=0 := by omega
    subst u
    simp only [pow_zero] at hfit
    omega
  obtain ⟨hw,hl⟩ := width_and_count (A:=A) hR hfit
  have h := RectanglePhysicalSuffixBound.prepared_length_le (W (lastLevel A R+1) R)
    (cardinal A u) (recipe A R) (fun j hj=>recipe_field_cardinal_width A R u hu hfit hj)
  exact h.trans (by unfold streamLength; gcongr)

theorem transfer_price {A R u : ℕ} (hR : 0<R) (hfit : R<2^u)
    {f : Factor} (hf : f∈recipe A R) :
    TensorStreamMachine.transferPrice (W (lastLevel A R+1) R) f≤transferClock A u := by
  have hu : 0<u := by
    by_contra h
    have hzero : u=0 := by omega
    subst u
    simp only [pow_zero] at hfit
    omega
  have hw := (width_and_count (A:=A) hR hfit).1
  have ha := factor_degree hu hfit (A:=A) hf
  unfold TensorStreamMachine.transferPrice transferClock
  omega

theorem decode_price {A R u w j : ℕ} (hu : 0<u) (hfit : R<2^u)
    (hw : w≤paddedWidth A u+1) (hf : Factor.paley j∈recipe A R) :
    PaleyAddressDecodeMachine.decodePrice w (2*j+1)≤decodeClock A u := by
  have ha := FullFieldMachine.cardinal_degree_le (recipe_field_cardinal_width A R u hu hfit hf)
  unfold PaleyAddressDecodeMachine.decodePrice PaleyAddressDecodeMachine.digitPrice decodeClock
  rw [DivisionMachine.sameWidth_price]
  have hpoly : 22*w^2+42*w+8+3*w+6=22*w^2+45*w+14 := by ring
  rw [hpoly]
  dsimp only
  change 2*j+1≤cardinal A u at ha
  gcongr

end Patience.Orders.Query.PreparedReaderPolynomial
