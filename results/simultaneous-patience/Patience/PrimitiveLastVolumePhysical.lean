module
public import Patience.PrimitiveLastVolumeFresh
public import Patience.PrimitiveLastVolumeLoss
public import Patience.PrimitiveRetention

/-! # A lower bound for the determinant of the actual first h integer columns -/
open Real Matrix
open scoped Matrix BigOperators
namespace Patience.Primitive

/-- The first h columns, in the paper's physical chronological order. -/
@[expose] public noncomputable def lastIntegerHead {h s t f : ℕ} (q : ℕ) (S : Fin h → Fin s → Bool)
    (x : Draw h s t f) : Matrix (Fin h) (Fin h) ℤ :=
  headMatrix (chronological (fun j => (sampledMatrix q S x).col j)) h

public theorem last_head_cast {h s t f q : ℕ} (S : Fin h → Fin s → Bool)
    (x : Draw h s t f) (hh : h≤s+t+f) :
    (lastIntegerHead q S x).map (Int.castRingHom ℝ) = headMatrix (lastStream q S x) h := by
  ext i j
  obtain ⟨c,hc⟩ := exists_phase_at (j.isLt.trans_le hh)
  change (((chronological (k:=ℤ) (fun z => (sampledMatrix q S x).col z) j.val i) : ℤ) : ℝ) =
    chronological (fun z => lastCode q S z (x z)) j.val i
  rw [←hc,chronological_at,chronological_at]
  dsimp only [lastCode]
  rw [physicalColumn_eq]

public theorem last_first_eq {h s t f q : ℕ} (S : Fin h → Fin s → Bool)
    (x : Draw h s t f) : headMatrix (lastStream q S x) s=firstBlock q S x := by
  ext i j
  change chronological (fun z => lastCode q S z (x z)) (timeOf (Sum.inl j : Phase s t f)) i = _
  simp only [chronological_at,lastCode,physicalColumn_eq]
  rfl

/-- Dichotomy on the two final phases; a final wide draw is reserved for the
primitive all-minors event and is **not** included in the volume product. -/
public theorem last_volume_physical {h s t L q r : ℕ} (hh : 0<h) (he : s+t+L=h)
    (S : Fin h → Fin s → Bool) (x : Draw h s t (L+1))
    (hz : ((-(√h)⁻¹) • ((signs S)ᵀ*firstBlock q S x)).det ≠ 0)
    (hl : s*log (q*√h/2)-20*r ≤ log |((-(√h)⁻¹) • ((signs S)ᵀ*firstBlock q S x)).det|)
    (hb : ∀ j : Fin t, ¬lastTube q S (.inr (.inl j)) x)
    (hw : ∀ j : Fin L, ¬lastTube q S (.inr (.inr j.castSucc)) x) :
    (lastIntegerHead q S x).det≠0 ∧ Upper.phi q h-
      (20*r+((t+L:ℕ):ℝ)*(log (3*(h:ℝ))+log (q*√h/2))) ≤
      log |((lastIntegerHead q S x).det:ℝ)| := by
  have hh' : 0<(h:ℝ) := by exact_mod_cast hh
  let δ := 1/(3*(h:ℝ))
  have hd : 0<δ := by dsimp [δ]; positivity
  have hd2 : δ^2=1/(9*(h:ℝ)^2) := by dsimp [δ]; ring
  let X := lastStream q S x
  have htail (j : Fin (t+L)) : δ^2 ≤ lastNorm (headMatrix X (s+j.val)) (X (s+j.val)) := by
    rcases finSumFinEquiv.surjective j with ⟨k,rfl⟩
    rw [hd2]
    cases k with
    | inl k => exact le_of_not_gt (hb k)
    | inr k =>
      have H := le_of_not_gt (hw k)
      change _ ≤ lastNorm (headMatrix X (s+t+k.val)) (X (s+t+k.val)) at H
      change _ ≤ lastNorm (headMatrix X (s+(t+k.val))) (X (s+(t+k.val)))
      exact (congrArg (fun m : ℕ => 1/(9*(h:ℝ)^2) ≤ lastNorm (headMatrix X m) (X m))
        (Nat.add_assoc s t k.val)).mp H
  let P := (-(√(h:ℝ))⁻¹) • (signs S)ᵀ
  have hp (i : Fin s) : ∑ j,P i j^2≤1 := by
    have hconst (j : Fin h) : P i j^2 = (√(h:ℝ))⁻¹^2 := by
      change ((-(√(h:ℝ))⁻¹) * (if S j i then 1 else -1))^2=_
      cases S j i <;> simp
    simp only [hconst,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [inv_pow,Real.sq_sqrt hh'.le]
    exact le_of_eq (mul_inv_cancel₀ hh'.ne')
  have H := last_volume_stream (by omega : s+(t+L)=h) X P hp δ hd htail
  have hp0 : P * headMatrix X s = (-(√h)⁻¹) • ((signs S)ᵀ*firstBlock q S x) := by
    rw [show headMatrix X s=firstBlock q S x from last_first_eq S x]
    exact Matrix.smul_mul _ _ _
  have hcast := last_head_cast (q:=q) S x (by omega : h≤s+t+(L+1))
  have hc : (headMatrix X h).det=((lastIntegerHead q S x).det:ℝ) := by
    exact (congrArg Matrix.det hcast).symm.trans ((Int.castRingHom ℝ).map_det _).symm
  rw [hp0,hc] at H
  have H' := last_volume_loss hh (by omega : s+(t+L)=h) _ _ hz hl H
  exact ⟨by exact_mod_cast H'.1,H'.2⟩

end Patience.Primitive
