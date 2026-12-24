module
public import Patience.PrimitiveProjection
public import Patience.PrimitiveExperiment

/-! # Observed sparse sign block in the sampling experiment -/

namespace Patience.Primitive

open Matrix

/-- Rectangular all-ones matrix (not an identity). -/
@[expose] public def ones (h m : ℕ) : Matrix (Fin h) (Fin m) ℝ := Matrix.of fun _ _ => 1

/-- The chosen signs of the normalized Hadamard matrix. -/
@[expose] public def signs {h m : ℕ} (S : Fin h → Fin m → Bool) : Matrix (Fin h) (Fin m) ℝ :=
  Matrix.of fun i j => if S i j then 1 else -1

/-- The signed unit changes actually sampled in the first block. -/
@[expose] public def changeMatrix {h s t f : ℕ} (S : Fin h → Fin s → Bool) (x : Draw h s t f) :
    Matrix (Fin h) (Fin s) ℝ := Matrix.of fun i j =>
    if (show Bool from x (.inl j) i) then (if S i j then 1 else -1) else 0

/-- The first block of the actual integer draw, cast to ℝ. -/
@[expose] public def firstBlock {h s t f : ℕ} (q : ℕ) (S : Fin h → Fin s → Bool) (x : Draw h s t f) :
    Matrix (Fin h) (Fin s) ℝ := Matrix.of fun i j => (sampledMatrix q S x i (.inl j) : ℝ)

public theorem firstBlock_eq {h s t f : ℕ} (q : ℕ) (S : Fin h → Fin s → Bool) (x : Draw h s t f) :
    firstBlock q S x = ((q:ℝ)/2) • (ones h s - signs S) + changeMatrix S x := by
  ext i j
  cases hs : S i j <;> cases hb : (show Bool from x (.inl j) i) <;>
    simp [firstBlock,sampledMatrix,ones,signs,changeMatrix,hs,hb] <;> ring

private theorem scaled_identity {h s : ℕ} (hh : 0 < h) (q : ℝ) (hq : 0 < q)
    (H E : Matrix (Fin h) (Fin s) ℝ) (horth : Hᵀ*H = (h : ℝ) • 1)
    (hz : Hᵀ * ones h s = 0) :
    (-(Real.sqrt h)⁻¹) • (Hᵀ * ((q/2) • (ones h s-H) + E)) =
      (q*Real.sqrt h/2) • (1+(-2/(q*h)) • (Hᵀ*E)) := by
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hs := Real.sqrt_pos.mpr hh'
  have hs2 := Real.sq_sqrt hh'.le
  have c1 : -(Real.sqrt h)⁻¹ * (-(q/2)*(h:ℝ)) = q*Real.sqrt h/2 := by
    field_simp; nlinarith [congrArg (q*·) hs2]
  have c2 : (q*Real.sqrt h/2)*(-2/(q*h)) = -(Real.sqrt h)⁻¹ := by
    field_simp; nlinarith [congrArg (q*·) hs2]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, hz, horth, zero_sub]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  let Iij : ℝ := (1 : Matrix (Fin s) (Fin s) ℝ) i j
  let Bij := (Hᵀ*E) i j
  change -(Real.sqrt h)⁻¹ * (q/2 * -((h:ℝ) * Iij) + Bij) =
    (q*Real.sqrt h/2)*(Iij + (-2/(q*h))*Bij)
  calc
    _ = (-(Real.sqrt h)⁻¹ * (-(q/2)*h))*Iij + -(Real.sqrt h)⁻¹ * Bij := by ring
    _ = _ := by rw [c1, ← c2]; ring

/-- The observed normalized projection of the sparse first block has the source's
full leading log-volume s log(q sqrt(h)/2), losing at most 20r on the bounded-change event. -/
public theorem firstBlock_projected_log {h s t f q : ℕ} (hh : 0 < h) (hq : 0 < q)
    (S : Fin h → Fin s → Bool) (x : Draw h s t f)
    (horth : (signs S)ᵀ * signs S = (h : ℝ) • 1) (hz : (signs S)ᵀ * ones h s = 0)
    (r : ℕ) (small : 16*(r:ℝ)^2 ≤ (q:ℝ)^2*h)
    (rows : ∀ i, (Finset.univ.filter fun j : Fin s => (show Bool from x (.inl j) i) = true).card ≤ r)
    (cols : ∀ j, (Finset.univ.filter fun i : Fin h => (show Bool from x (.inl j) i) = true).card ≤ r) :
    let P := (-(Real.sqrt h)⁻¹) • ((signs S)ᵀ*firstBlock q S x)
    P.det ≠ 0 ∧ s*Real.log (q*Real.sqrt h/2)-20*r ≤ Real.log |P.det| := by
  let H := signs S
  let E := changeMatrix S x
  have absE (i j) : |E i j| = if (show Bool from x (.inl j) i) then 1 else 0 := by
    cases hs : S i j <;> cases hb : (show Bool from x (.inl j) i) <;> simp [E,changeMatrix,hs,hb]
  have rg (i) : ∑ j, |E i j| ≤ r := by
    simp only [absE]
    simpa using (show ((Finset.univ.filter fun j : Fin s => (show Bool from x (.inl j) i) = true).card : ℝ) ≤ r by exact_mod_cast rows i)
  have cg (j) : ∑ i, |E i j| ≤ r := by
    simp only [absE]
    simpa using (show ((Finset.univ.filter fun i : Fin h => (show Bool from x (.inl j) i) = true).card : ℝ) ≤ r by exact_mod_cast cols j)
  have hH (i j) : |H i j| ≤ 1 := by cases hS : S i j <;> simp [H,signs,hS]
  have hE (i j) : |E i j| ≤ 1 := by rw [absE]; split <;> norm_num
  obtain ⟨hne, hl⟩ := projected_volume_loss hh q r (by exact_mod_cast hq) (by positivity) small H E horth hH hE rg cg
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have ha : 0 < (q:ℝ)*Real.sqrt h/2 := by positivity
  dsimp only
  rw [firstBlock_eq, scaled_identity hh q hq' (signs S) (changeMatrix S x) horth hz, Matrix.det_smul, Fintype.card_fin]
  constructor
  · exact mul_ne_zero (pow_ne_zero _ ha.ne') hne
  · rw [abs_mul, abs_of_pos (pow_pos ha _), Real.log_mul (pow_ne_zero _ ha.ne') (abs_ne_zero.mpr hne), Real.log_pow]
    linarith

end Patience.Primitive
