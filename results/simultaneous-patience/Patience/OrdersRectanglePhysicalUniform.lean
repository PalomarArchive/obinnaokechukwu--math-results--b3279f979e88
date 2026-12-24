module
public import Patience.OrdersRectanglePhysicalEmissionBound

/-! # Uniform polynomial transition ceiling for the complete staged rectangle
Every authentic source-stage transition is included at sufficient stored raw
width u. For each original fixed parameter A, the ceiling is an explicit
polynomial expression in u (all exported component formulas are positive
sums/products and fixed powers). No numeric gate bill is used. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePhysicalUniform

open Patience.Orders.Binary

def polynomial (A u : ℕ) : ℕ :=
  let L := u^(A+1)
  let w := 96*L^2+u+13
  RectanglePreparedFallback.price u+1+
    RectanglePhysicalGreedyBound.greedyPolynomial A u+1+
    RectanglePhysicalEmissionBound.emissionPolynomial A u+
    RectanglePhysicalSuffixBound.postPolynomial u w u (27*L)

theorem raw_prepared_le (A u R : ℕ) (hR : 0<R) (hR' : R<2^u) :
    RectanglePreparedTensorMachine.price A u R≤RectanglePhysicalGreedyBound.greedyPolynomial A u+
      1+RectanglePhysicalEmissionBound.emissionPolynomial A u := by
  have h0 := RectanglePhysicalGreedyBound.physical_greedy_uniform A u R hR hR'
  have h1 := RectanglePhysicalEmissionBound.physical_emission_uniform A u R hR hR'
  unfold RectanglePreparedTensorMachine.price
  exact Nat.add_le_add (Nat.add_le_add_right h0 1) h1

theorem full_price_le {A u m n rank : ℕ} (_hm : m<2^u) (hn : n<2^u)
    (hkp : 0<rank) (hL : 23≤min m n-rank+1) :
    RectanglePhysicalComplete.price A u m n rank≤polynomial A u := by
  let N := min m n
  let T := N-rank+1
  let R := cap T
  let w := W (lastLevel A R+1) R
  let L' := u^(A+1)
  let w' := 96*L'^2+u+13
  have hN : N<2^u := (min_le_right ..).trans_lt hn
  have hT : T≤N := by unfold T;omega
  have hR3 : 3≤T := by exact (by decide : 3≤23).trans hL
  have hR : 0<R := (le_cap_iff (r:=1) hR3).mpr (by omega)
  have hc : R*R+R+3≤T := (le_cap_iff hR3).mp (show R≤cap T from le_rfl)
  have hR' : R<2^u := by omega
  have h0 := raw_prepared_le A u R hR hR'
  have h1 : RectanglePhysicalSuffixBound.suffixPrice u w (recipe A R)≤
      RectanglePhysicalSuffixBound.postPolynomial u w' u (27*L') :=
    RectanglePhysicalSuffixBound.selected_suffix_from_raw_width A u R hR hR'
  have h2 : RectangleRawLargePayoff.price A u w R≤
      RectanglePhysicalGreedyBound.greedyPolynomial A u+1+
        RectanglePhysicalEmissionBound.emissionPolynomial A u+
        RectanglePhysicalSuffixBound.postPolynomial u w' u (27*L') := by
    have hp : RectangleRawLargePayoff.price A u w R=
        RectanglePreparedTensorMachine.price A u R+RectanglePhysicalSuffixBound.suffixPrice u w (recipe A R) := by
      unfold RectangleRawLargePayoff.price RectanglePhysicalSuffixBound.suffixPrice
      omega
    rw [hp]
    exact Nat.add_le_add h0 h1
  change max (RectanglePreparedFallback.price u+1) (RectangleRawLargePayoff.price A u w R)≤
    RectanglePreparedFallback.price u+1+RectanglePhysicalGreedyBound.greedyPolynomial A u+1+
      RectanglePhysicalEmissionBound.emissionPolynomial A u+
      RectanglePhysicalSuffixBound.postPolynomial u w' u (27*L')
  apply max_le
  · omega
  · omega

theorem raw_rectangle_uniform {A u m n rank q i j : ℕ}
    (hm : m<2^u) (hn : n<2^u) (hk : rank<2^u) (hkp : 0<rank) (hq : q<2^u)
    (hi : i<2^u) (hj : j<2^u) :
    ∃ ticks≤polynomial A u,
      RectanglePhysicalComplete.Ran A u m n rank q i j (bits u (rectPayoff A m n rank q i j)) ticks := by
  by_cases hL : 23≤min m n-rank+1
  · obtain ⟨k,hk',he⟩ := RectanglePhysicalComplete.physical_raw_rectangle (A:=A) (q:=q) hm hn hk hkp hq hi hj
    exact ⟨k,hk'.trans (full_price_le hm hn hkp hL),he⟩
  · obtain ⟨p,hp⟩ := RectanglePhysicalComplete.physical_fallback (A:=A) (q:=q)
      hm hn hk hi hj (Or.inr (Or.inr hL))
    have hb : RectanglePreparedFallback.price u+1≤polynomial A u := by
      dsimp only [polynomial]
      omega
    exact ⟨_,hb,.fallback p hp⟩

end Patience.Orders.Query.RectanglePhysicalUniform
