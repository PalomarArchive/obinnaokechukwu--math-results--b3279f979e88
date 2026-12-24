module
public import Patience.OrdersRectangleSerialCoreRegisterTM2
public import Patience.OrdersChosenPreparedOneTape

/-! The direct entry query uses the existing physical six-field wire
format with three literal zero padding fields. All supplied indices
are below the chosen order, itself no larger than R, so the common
width is exactly the binary input length of R. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenEntrySerialTM2
open Patience.Orders.Binary
open RectangleSerialInputTM2

theorem input_length_mono {x y : ℕ} (h : x≤y) : inputLength x≤ inputLength y := by
  unfold inputLength
  exact Nat.succ_le_succ (Nat.log_mono_right h)

theorem direct_width {R i j : ℕ} (hi : i≤R) (hj : j≤R) :
    commonWidth R 0 0 0 i j=inputLength R := by
  have hi' := input_length_mono hi
  have hj' := input_length_mono hj
  have hz := input_length_mono (Nat.zero_le R)
  unfold commonWidth widths
  simp only [List.foldr_cons,List.foldr_nil]
  omega

theorem direct_length {R i j : ℕ} (hi : i≤R) (hj : j≤R) :
    totalLength R 0 0 0 i j≤6*inputLength R := by
  have hi' := input_length_mono hi
  have hj' := input_length_mono hj
  have hz := input_length_mono (Nat.zero_le R)
  unfold totalLength widths
  simp only [List.sum_cons,List.sum_nil]
  omega

theorem direct_clock {R i j C d : ℕ} (hi : i≤R) (hj : j≤R) :
    C*(totalLength R 0 0 0 i j+1)^(2*d)≤
      (C*6^(2*d))*(inputLength R+1)^(2*d) := by
  have h := direct_length hi hj
  have h' : totalLength R 0 0 0 i j+1≤6*(inputLength R+1) := by omega
  calc
    _ ≤ C*(6*(inputLength R+1))^(2*d) := by gcongr
    _ = _ := by rw [Nat.mul_pow,Nat.mul_assoc]

end Patience.Orders.Query.ChosenEntrySerialTM2
