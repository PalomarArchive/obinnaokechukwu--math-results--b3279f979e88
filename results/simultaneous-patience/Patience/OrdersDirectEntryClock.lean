module
public import Patience.OrdersFinalClockPolynomial

/-! # Direct selected-order entry polynomial clock
The same arithmetic bound used by the rectangle core covers the
direct binary selected-order entry request, without invoking raw
rectangle geometry or assuming an externally supplied order. -/
@[expose] public section
namespace Patience.Orders.Query.FinalClockPolynomial
open Patience.Orders.Binary

/-- A nonnegative clock whose fixed shift is bounded polynomially
is itself polynomially bounded, including the finitely many small
unshifted inputs. This does not assume monotonicity. -/
theorem unshift {f : ℕ→ℕ} {c : ℕ} (h : Bounded (fun u=>f (u+c))) : Bounded f := by
  obtain ⟨a,d,hd,h⟩ := h
  let b := ∑ u∈Finset.range c, f u
  refine ⟨a+b,d,hd,?_⟩
  intro u
  by_cases hu : c≤u
  · have h' := h (u-c)
    change f (u-c+c)≤a*(u-c+1)^d at h'
    rw [Nat.sub_add_cancel hu] at h'
    have hm := Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.sub_le u c)) d
    exact h'.trans (Nat.mul_le_mul (Nat.le_add_right ..) hm)
  · have hmem : u∈Finset.range c := Finset.mem_range.mpr (by omega)
    have hb : f u≤b := Finset.single_le_sum (fun _ _=>Nat.zero_le _) hmem
    exact hb.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)) |>.trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))

theorem chosen_prepared (A : ℕ) : Bounded (ChosenPreparedStreamTM2.timeBound A) := by
  apply unshift (c:=8)
  apply mono (geometry A)
  intro u
  unfold RectangleGeometryTraceTM2.price RectanglePayoffHeadTM2.price
    RectanglePreparedGeometryTM2.price RectangleRawPreparedTM2.price
  dsimp only
  have hm := le_max_right (116*u+368)
      (RectangleRawCapTM2.price u+1+ChosenPreparedStreamTM2.timeBound A (u+8)+1+
       RectanglePreparedGeometryTM2.copyPrice u+
       RecipeRawGeometryOperandsMachine.price u (ChosenPreparedStreamTM2.maxWidth A (u+8)+1)+
       RecipeNumberedGeometryMachine.price u+3)
  omega

theorem direct_entry (A : ℕ) : Bounded (fun u=>ChosenPreparedStreamTM2.timeBound A u+
    RecipePreparedQueryLoadMachine.price u (PreparedReaderPolynomial.paddedWidth A u)+
    PreparedReaderPolynomial.readClock A u+4) := by
  have hW : Bounded (PreparedReaderPolynomial.paddedWidth A) := by
    unfold PreparedReaderPolynomial.paddedWidth
    exact add (add (mul (const 96) (power (power identity (A+1)) 2)) identity) (const 13)
  have hLoad : Bounded (fun u=>RecipePreparedQueryLoadMachine.price u
      (PreparedReaderPolynomial.paddedWidth A u)) := by
    unfold RecipePreparedQueryLoadMachine.price
    exact add (add (mul (const 2) identity) (mul (const 16) hW)) (const 10)
  exact add (add (add (chosen_prepared A) hLoad) (reader A)) (const 4)

theorem direct_entry_exact (A : ℕ) : Bounded (fun u=>ChosenPreparedStreamTM2.timeBound A u+
    RecipePreparedQueryLoadMachine.price u (PreparedReaderPolynomial.paddedWidth A u)+
    PreparedReaderPolynomial.readClock A u+3) :=
  mono (direct_entry A) (fun _=>by omega)

end Patience.Orders.Query.FinalClockPolynomial
