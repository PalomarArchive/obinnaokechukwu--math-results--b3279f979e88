module
public import Patience.PrimitiveSupportDecay

/-! # The first half of the full three-phase game experiment -/

namespace Patience.Primitive
open Matrix FiniteLaw

private def prefixTest {h s t f n H : ℕ} (e : Fin n ↪ Fin s) (y : Fin n → Fin h → Bool) :
    (j : Phase s t f) → (Fin h → EntryChoice H j) → Prop
    | .inl j,v => ∀ w, e w=j → v=y w
    | .inr _,_ => True

/-- Marginalizing all the fresh columns in the full experiment recovers independent
sparse columns at the selected (e.g. first h/2) indices, for arbitrary events. -/
public theorem experiment_sparse_prefix {h s t f n : ℕ} (hh : 0 < h) (e : Fin n ↪ Fin s)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (E : (Fin n → Fin h → Bool) → Prop) :
    (experiment (s:=s) (t:=t) (f:=f) hh u hu hu').prob (fun x => E (fun j => x (.inl (e j)))) =
      (independent (fun _ : Fin n => bits (Fin h) u hu hu')).prob E := by
  classical
  let μ (j : Phase s t f) := independent (fun _ : Fin h => entryLaw (h^20) (Nat.pow_pos hh) u hu hu' j)
  let ν := bits (Fin h) u hu hu'
  change (independent μ).prob _ = _
  apply pullback_of_atoms (independent μ) (independent (fun _ : Fin n => ν)) (fun x j => x (.inl (e j))) _ E
  intro y
  let P := @prefixTest h s t f n (h^20) e y
  have he (x : Draw h s t f) : (fun j : Fin n => x (.inl (e j))) = y ↔ ∀ j, P j (x j) := by
    constructor
    · intro H j; cases j with
      | inl j => intro w hw; subst j; exact congrFun H w
      | inr j => trivial
    · intro H; exact funext fun w => H (.inl (e w)) w rfl
  refine (prob_congr (independent μ) he).trans ?_
  rw [independent_rectangle μ P,independent_weight]
  let m := e.trans (Function.Embedding.inl : Fin s ↪ Phase s t f)
  symm
  apply Fintype.prod_of_injective m m.injective
  · intro j hj
    apply (prob_congr _ (F := fun _ => True) _).trans (prob_true _)
    intro z; constructor
    · intro; trivial
    · intro; cases j with
      | inl j => exact fun w hw => (hj ⟨w,congrArg Sum.inl hw⟩).elim
      | inr j => trivial
  · intro w
    symm
    change ν.prob (fun z => ∀ a, e a=e w → z = y a) = ν.weight (y w)
    apply (prob_congr _ (F := fun z => z = y w) _).trans (prob_single _ _)
    intro z; constructor
    · intro h; exact h w rfl
    · intro h a ha; simp [e.injective ha,h]

/-- Vanishing failure probability for the actual sampled prefix, not for a surrogate
square matrix. The thresholds g=floor(h/65536) and n=floor(h/2) are explicit. -/
public theorem phase_support_bound {h s t f q : ℕ} (hh : 42 ≤ h) (hq : 0 < q)
    (hlq : Real.log q ≤ h) (hs : h/2 ≤ s) (S : Fin h → Fin s → Bool)
    (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/2) (hbudget : 1024*Real.log h ≤ u*h) :
    (experiment (s:=s) (t:=t) (f:=f) (by omega : 0<h) u hu.le (by linarith)).prob
      (fun x => ∃ (p : ℕ) (_ : p.Prime) (v : Fin h → ZMod p), v ≠ 0 ∧
        v ᵥ* (((sampledMatrix q S x).submatrix id (fun j : Fin (h/2) => Sum.inl (Fin.castLE hs j))).map
          (Int.castRingHom (ZMod p))) = 0 ∧ (rowSupport v).card ≤ h/65536) ≤ supportFailure h := by
  classical
  let e : Fin (h/2) ↪ Fin s := ⟨Fin.castLE hs,Fin.castLE_injective hs⟩
  let base := fun j i => if S i (e j) then (0:ℤ) else q
  let sign := fun j i => if S i (e j) then (1:ℤ) else -1
  let E := fun y => ∃ (p : ℕ) (_ : p.Prime) (v : Fin h → ZMod p), v ≠ 0 ∧
    v ᵥ* (sparseMatrix base sign y).map (Int.castRingHom (ZMod p)) = 0 ∧ (rowSupport v).card ≤ h/65536
  have he (x : Draw h s t f) : (sampledMatrix q S x).submatrix id
      (fun j : Fin (h/2) => Sum.inl (Fin.castLE hs j)) = sparseMatrix base sign (fun j => x (.inl (e j))) := by
    ext i j
    change sampledMatrix q S x i (.inl (e j)) = sparseColumn (base j) (sign j) (x (.inl (e j))) i
    cases hs' : S i (e j) <;> cases hb : (show Bool from x (.inl (e j)) i) <;>
      simp [sampledMatrix,sparseColumn,base,sign,hs',hb,sub_eq_add_neg]
  have hb (j i) (b : Bool) : |((base j i + if b then sign j i else 0:ℤ):ℝ)| ≤ Real.exp (20*(h:ℝ)) := by
    have hqr : (0:ℝ)<q := by exact_mod_cast hq
    have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    have he : (q:ℝ) ≤ Real.exp (20*(h:ℝ)) := (Real.log_le_iff_le_exp hqr).mp (by linarith [Nat.cast_nonneg (α:=ℝ) h])
    calc
      _ ≤ (q:ℝ) := by
        cases hz : S i (e j) <;> cases b <;> simp [base,sign,hz,abs_le] <;> linarith
      _ ≤ _ := he
  calc
    _ = (experiment (s:=s) (t:=t) (f:=f) (by omega : 0<h) u hu.le (by linarith)).prob
        (fun x => E (fun j => x (.inl (e j)))) := prob_congr _ fun x => by simp only [he x]; rfl
    _ = _ := experiment_sparse_prefix _ e _ _ _ E
    _ ≤ _ := simultaneous_support_decay hh (by omega) (by omega) (by omega) (by omega) base sign
      (fun j i => by cases he : S i (e j) <;> simp [sign,he]) hb u hu hu' hbudget

end Patience.Primitive
