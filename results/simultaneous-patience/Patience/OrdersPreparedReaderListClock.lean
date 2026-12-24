module
public import Patience.OrdersPreparedReaderPolynomial

/-! # Literal source list price and one-head polynomial majorants
The source factor list is the selected recipe itself, not an arbitrary
supplied factor count. Exact membership bounds are preserved through
the sum over the entire traversal, including repeated factor records. -/
@[expose] public section
namespace Patience.Orders.Query.PreparedReaderPolynomial
open Patience.Orders.Binary

def headClock (A u : ℕ) : ℕ :=
  transferClock A u+44*(paddedWidth A u)^2+96*paddedWidth A u+28

def fieldClock (A u : ℕ) : ℕ := 542000*(cardinal A u+1)^5

theorem head_price {A R u : ℕ} (hR : 0<R) (hfit : R<2^u)
    {f : Factor} (hf : f∈recipe A R) :
    let w := W (lastLevel A R+1) R
    TensorStreamMachine.transferPrice w f+44*w^2+96*w+28≤headClock A u := by
  dsimp only
  have hw := (width_and_count (A:=A) hR hfit).1
  have ht := transfer_price hR hfit hf
  unfold headClock
  gcongr

theorem sum_le_count (fs : List Factor) (cost : Factor → ℕ) (B : ℕ)
    (h : ∀ f∈fs,cost f≤B) : (fs.map cost).sum≤fs.length*B := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have hh := h f List.mem_cons_self
    have ht := ih (fun g hg=>h g (List.mem_cons_of_mem _ hg))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem selected_sum_le {A R u : ℕ} (hR : 0<R) (hfit : R<2^u)
    (cost : Factor → ℕ) (B : ℕ) (h : ∀ f∈recipe A R,cost f≤B) :
    ((recipe A R).map cost).sum≤u*B :=
  (sum_le_count _ _ _ h).trans (Nat.mul_le_mul_right _ (width_and_count hR hfit).2)

end Patience.Orders.Query.PreparedReaderPolynomial
