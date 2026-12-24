module
public import Patience.PrimitiveStages
public import Patience.PrimitiveRatesSum
/-! # Deterministic cover of a small-prime deficient prefix by guarded fresh losses -/
@[expose] public section
namespace Patience.Primitive
open Matrix FiniteLaw Rates Finset

/-- A deficient prefix of length n necessarily lost a column strictly before n. -/
theorem exists_prefix_loss {h n : ℕ} {k : Type} [Field k] (X : ℕ → Fin h → k)
    (hr : (headMatrix X n).rank < n) : ∃ r : Fin n, loses X r.val := by
  classical
  by_contra! H
  have hi : ∀ j≤n, j≤(headMatrix X j).rank := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have ha := ih (by omega)
      have hs := prefix_rank_step X j
      rw [ite_eq_right (H ⟨j,by omega⟩)] at hs
      omega
  exact (not_lt_of_ge (hi n le_rfl)) hr

/-- A guard and a rank loss on the current physical column. The guard cannot see the current draw. -/
def prefixCharge {h : ℕ} (q : ℕ) (S : Fin h → Fin (sparseCount h) → Bool)
    (p : ℕ) (j : Stages h) (x : Draw h (sparseCount h) (binaryCount h) 65) : Prop :=
  let M := headMatrix (path q S x) (timeOf j)
  stageGuard M p ∧ (fun i => (sampledMatrix q S x i j : ZMod p)) ∈
    (M.map (Int.castRingHom (ZMod p))).mulVecLin.range

/-- Deficiency after the two nonwide phases is covered by a guarded loss, with
the single good-support event used only to prove deterministic inclusion. -/
theorem short_loss_cover {h q p : ℕ} (hr : Room h) (hp : p.Prime)
    (S : Fin h → Fin (sparseCount h) → Bool) (x : Draw h (sparseCount h) (binaryCount h) 65)
    (hs : ¬badSupport (headMatrix (path q S x) (h/2)) (h/65536))
    (hf : ((headMatrix (path q S x) (h-64)).map (Int.castRingHom (ZMod p))).rank < h-64) :
    (∃ j : Fin (sparseCount h),prefixCharge q S p (.inl j) x) ∨
    ∃ j : Fin (binaryCount h),prefixCharge q S p (.inr (.inl j)) x := by
  let : Fact p.Prime := ⟨hp⟩
  let stream := path q S x
  let modstream := fun t i => (stream t i : ZMod p)
  obtain ⟨r,hl⟩ := exists_prefix_loss modstream hf
  obtain ⟨_,_,_,hsb,hall⟩ := stage_sizes hr
  obtain ⟨j,hj⟩ := exists_phase_at (s:=sparseCount h) (t:=binaryCount h) (f:=65) (r:=r.val)
    (by have := r.isLt; omega)
  have bound : (headMatrix modstream (timeOf j)).rank ≤ timeOf j := by
    simpa using (headMatrix modstream (timeOf j)).rank_le_card_width
  have hg : stageGuard (headMatrix stream (timeOf j)) p :=
    ⟨hp, show (headMatrix modstream (timeOf j)).rank < h by have := r.isLt; omega,
      fun H => support_propagates stream H hp hs⟩
  have eqcol (i : Fin h) : stream (timeOf j) i = sampledMatrix q S x i j :=
    congrFun (chronological_at (fun a => (sampledMatrix q S x).col a) j) i
  have he : prefixCharge q S p j x := by
    refine ⟨hg,?_⟩
    change (fun i => (sampledMatrix q S x i j : ZMod p)) ∈ (headMatrix modstream (timeOf j)).mulVecLin.range
    simp only [←eqcol]
    change loses modstream (timeOf j)
    simpa only [hj] using hl
  rcases j with j|j|j
  · exact Or.inl ⟨_,he⟩
  · exact Or.inr ⟨_,he⟩
  · simp only [timeOf] at hj; have := r.isLt; omega

end Patience.Primitive
end
