module

public import GraphSpectrum.Codes

@[expose] public section

/-!
# Reusing a catalyst

In §5.1 the same graph Z appears on both sides. Multiply two comparisons
by reassociating around that single factor, rather than taking the power
of a map with n independent copies of Z.
-/
namespace GraphSpectrum
namespace Graph

variable {U V Z : Graph} {a b : ℕ}

theorem Equivalent.copies (h : U.Equivalent V) (m : ℕ) :
    (U.copies m).Equivalent (V.copies m) :=
  ⟨h.1.copies_mono m, h.2.copies_mono m⟩

theorem strong_swap (G H K : Graph) :
    (G.strong (H.strong K)).Equivalent (H.strong (G.strong K)) :=
  (strong_assoc G H K).symm.trans
    (((strong_comm G H).strong (.refl K)).trans (strong_assoc _ _ _))

theorem strong_interchange (G H K L : Graph) :
    ((G.strong H).strong (K.strong L)).Equivalent ((G.strong K).strong (H.strong L)) :=
  (strong_assoc G H _).trans (((Equivalent.refl G).strong (strong_swap H K L)).trans
    (strong_assoc G K _).symm)

theorem copies_product (G H : Graph) (m n : ℕ) :
    ((G.copies m).strong (H.copies n)).Equivalent ((G.strong H).copies (m * n)) :=
  (strong_interchange (edgeless m) G (edgeless n) H).trans
    ((edgeless_mul m n).symm.strong (.refl _))

theorem split_copies (G H Z : Graph) (m n : ℕ) :
    (((G.strong H).strong Z).copies (m*n)).Equivalent
      ((G.copies m).strong ((H.strong Z).copies n)) :=
  ((strong_assoc G H Z).copies _).trans (copies_product G (H.strong Z) m n).symm

/-- Carry an extra input factor, carrying only one Z through the conversion. -/
theorem Compare.carry_left (h : (U.strong Z).copies b ≼ (V.strong Z).copies a)
    (G : Graph) (c : ℕ) :
    ((G.strong U).strong Z).copies (c * b) ≼ ((G.strong V).strong Z).copies (c * a) :=
  (split_copies G U Z c b).1.trans (((Compare.refl (G.copies c)).strong_mono h).trans
    (split_copies G V Z c a).2)

theorem Compare.carry_right (h : (U.strong Z).copies b ≼ (V.strong Z).copies a)
    (G : Graph) (c : ℕ) :
    ((U.strong G).strong Z).copies (b * c) ≼ ((V.strong G).strong Z).copies (a * c) := by
  rw [Nat.mul_comm b c, Nat.mul_comm a c]
  exact (((strong_comm U G).strong (.refl Z)).copies _).1.trans
    ((h.carry_left G c).trans (((strong_comm G V).strong (.refl Z)).copies _).1)

theorem Compare.iterate (h : (U.strong Z).copies b ≼ (V.strong Z).copies a) (n : ℕ) :
    ((U.power n).strong Z).copies (b ^ n) ≼ ((V.power n).strong Z).copies (a ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact (((U.power_zero.trans V.power_zero.symm).strong (.refl Z)).copies 1).1
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (((U.power_succ n).strong (.refl Z)).copies _).1.trans
      ((ih.carry_left U b).trans ((h.carry_right (V.power n) (a ^ n)).trans
        (((V.power_succ n).strong (.refl Z)).copies _).2))

theorem attach (G : Graph) (hZ : Nonempty Z.V) : G ≼ G.strong Z :=
  G.strong_one.2.trans ((Compare.refl G).strong_mono (one_le hZ))

theorem drop_to_labels (G Z : Graph) (m : ℕ) :
    (G.strong Z).copies m ≼ G.copies (Z.card * m) := by
  rw [Nat.mul_comm]
  exact (((strong_comm G Z).1.trans (Z.le_edgeless.strong_mono (.refl G))).copies_mono m).trans
    (copies_mul G _ _).2

end Graph

/-- Strengthened form valid even for zero labels or zero steps. -/
theorem reuse_all {U V Z : Graph} {a b : ℕ} (hZ : Nonempty Z.V)
    (h : (U.strong Z).copies b ≼ (V.strong Z).copies a) (n : ℕ) :
    (U.power n).copies (b ^ n) ≼ ((U.power n).strong Z).copies (b ^ n) ∧
    ((U.power n).strong Z).copies (b ^ n) ≼ ((V.power n).strong Z).copies (a ^ n) ∧
    ((V.power n).strong Z).copies (a ^ n) ≼ (V.power n).copies (Z.card * a ^ n) :=
  ⟨(Graph.attach (U.power n) hZ).copies_mono _, h.iterate n, Graph.drop_to_labels _ _ _⟩

/-- Lemma 5.1 with precisely the positive inputs in the manuscript. -/
theorem reuse {U V Z : Graph} {a b : ℕ} (hZ : Nonempty Z.V)
    (_ha : 0 < a) (_hb : 0 < b) (h : (U.strong Z).copies b ≼ (V.strong Z).copies a)
    (n : ℕ) (_hn : 0 < n) :
    (U.power n).copies (b ^ n) ≼ ((U.power n).strong Z).copies (b ^ n) ∧
    ((U.power n).strong Z).copies (b ^ n) ≼ ((V.power n).strong Z).copies (a ^ n) ∧
    ((V.power n).strong Z).copies (a ^ n) ≼ (V.power n).copies (Z.card * a ^ n) :=
  reuse_all hZ h n

end GraphSpectrum
