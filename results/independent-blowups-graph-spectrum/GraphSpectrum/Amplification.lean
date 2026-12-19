module

public import GraphSpectrum.Codes
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# A strict loss persists under amplification

The general constructions in §6.2 use one fixed spectral point throughout.
Two successive independent tags can be flattened without loss, whereas
spreading the digits of one long tag across coordinates gives a comparison
only in the direction required for amplification.
-/

namespace GraphSpectrum

namespace Graph

theorem blowup_one (G : Graph) : (G.blowup 1).Equivalent G := by
  let e := Equiv.prodUnique G.V (Fin 1)
  apply equivalent_of_equiv e
  intro x y
  refine (conf_blowup (G := G) x y).trans ?_
  exact or_comm.trans (or_congr e.injective.eq_iff.symm Iff.rfl)

private theorem blowup_adj_iff {G : Graph} {m : ℕ} (x y : G.V × Fin m) :
    (G.blowup m).graph.Adj x y ↔ G.graph.Adj x.1 y.1 := by
  constructor
  · intro h
    exact ((conf_blowup (G := G) x y).mp (.inr h)).resolve_right h.ne
  · intro h
    exact ((conf_blowup (G := G) x y).mpr (.inl h)).resolve_left
      (fun he => h.ne (congrArg Prod.fst he))

theorem blowup_mul (G : Graph) (m n : ℕ) :
    ((G.blowup m).blowup n).Equivalent (G.blowup (m*n)) := by
  let e := (Equiv.prodAssoc G.V (Fin m) (Fin n)).trans
    (Equiv.prodCongr (Equiv.refl G.V) finProdFinEquiv)
  apply equivalent_of_equiv e
  intro x y
  refine (conf_blowup (G := G.blowup m) x y).trans ?_
  exact (or_congr (blowup_adj_iff (G := G) x.1 y.1) e.injective.eq_iff.symm).trans
    (conf_blowup (G := G) (e x) (e y)).symm

/-- At equal outer words, confusability of all coordinates forces the
entire base-m expansion to coincide. -/
theorem blowup_power_le (G : Graph) (m n : ℕ) :
    (G.power n).blowup (m^n) ≼ (G.blowup m).power n := by
  let d : Fin (m^n) ≃ (Fin n → Fin m) := finFunctionFinEquiv.symm
  refine ⟨fun x i => (x.1 i, d x.2 i), ?_⟩
  rintro ⟨x,s⟩ ⟨y,t⟩ h
  have hi (i : Fin n) : G.graph.Adj (x i) (y i) ∨ (x i,d s i) = (y i,d t i) :=
    (conf_blowup (G := G) _ _).mp ((conf_power (G := G.blowup m) _ _).mp h i)
  apply (conf_blowup (G := G.power n) _ _).mpr
  by_cases he : x = y
  · subst y
    exact .inr (Prod.ext rfl (d.injective (funext fun i =>
      congrArg Prod.snd ((hi i).resolve_left (fun ha => ha.ne rfl)))))
  · left
    have hc : (G.power n).conf x y := (conf_power (G := G) x y).mpr fun i =>
      (hi i).elim Or.inr (fun he' => .inl (congrArg Prod.fst he'))
    exact hc.resolve_left he

end Graph

theorem power_ratio (G : Graph) {f : Graph → ℝ} (hf : IsSpectral f) (m n : ℕ) :
    f ((G.copies m).power n) / f ((G.blowup m).power n) =
      ((m : ℝ) * f G / f (G.blowup m)) ^ n := by
  rw [hf.power, hf.power, hf.copies, div_pow]

/-- A strict loss at tag size 2^k forces a strict loss at some doubling. -/
theorem strict_doubling_of {G : Graph} {f : Graph → ℝ} (hf : IsSpectral f) {k : ℕ}
    (h : f (G.blowup (2^k)) < ((2^k : ℕ) : ℝ) * f G) :
    ∃ i : ℕ, i < k ∧ f ((G.blowup (2^i)).blowup 2) < 2 * f (G.blowup (2^i)) := by
  induction k with
  | zero =>
    rw [pow_zero, hf.congr G.blowup_one, Nat.cast_one, one_mul] at h
    exact (lt_irrefl _ h).elim
  | succ k ih =>
    by_cases h' : f ((G.blowup (2^k)).blowup 2) < 2 * f (G.blowup (2^k))
    · exact ⟨k,Nat.lt_succ_self k,h'⟩
    · rw [pow_succ, ← hf.congr (G.blowup_mul _ _), Nat.cast_mul, Nat.cast_ofNat] at h
      have hprev : f (G.blowup (2^k)) < ((2^k : ℕ) : ℝ) * f G := by
        linarith only [h,le_of_not_gt h']
      obtain ⟨i,hi,hi'⟩ := ih hprev
      exact ⟨i,Nat.lt_succ_of_lt hi,hi'⟩

theorem amplification_bound {G : Graph} (hG : Nonempty G.V) {f : Graph → ℝ}
    (hf : IsSpectral f) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ((m : ℝ) * f G / f (G.blowup m)) ^ n ≤
      ((m : ℝ)^n * f (G.power n)) / f ((G.power n).blowup (m^n)) := by
  have hB : Nonempty ((G.power n).blowup (m^n)).V :=
    ⟨((Graph.power_nonempty hG n).some,⟨0,pow_pos hm n⟩)⟩
  rw [div_pow, mul_pow, hf.power]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (hf.nonneg _) _))
    (hf.pos hB) ((hf.mono (G.blowup_power_le m n)).trans_eq (hf.power _ _))

/-- The spectral point is fixed before choosing the desired ratio. -/
theorem amplification_of {G : Graph} (hG : Nonempty G.V) {f : Graph → ℝ}
    (hf : IsSpectral f) {m : ℕ} (hm : 0 < m)
    (h : f (G.blowup m) < (m : ℝ) * f G) :
    ∀ M : ℝ, ∃ (X : Graph) (k : ℕ), Nonempty X.V ∧ 0 < k ∧
      M < f X * f (Graph.edgeless k) / f (X.blowup k) := by
  intro M
  have hB : Nonempty (G.blowup m).V := ⟨(hG.some,⟨0,hm⟩)⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M ((one_lt_div (hf.pos hB)).mpr h)
  refine ⟨G.power n,m^n,Graph.power_nonempty hG n,pow_pos hm n,hn.trans_le ?_⟩
  rw [hf.edgeless, Nat.cast_pow, mul_comm (f (G.power n))]
  exact amplification_bound hG hf hm n

end GraphSpectrum
