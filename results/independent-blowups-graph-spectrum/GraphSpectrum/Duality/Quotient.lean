module

public import GraphSpectrum.Comparison
public import GraphSpectrum.Duality.Cone
public import GraphSpectrum.Duality.Translation

@[expose] public section

/-!
# Applying the integral price cone to graphs

Here mutual cohomomorphism is only a device for writing commutative semiring
arithmetic. Order on representatives is *definitionally* the comparison in
§2. We pull the separated functional back to actual labelled finite graphs.
-/

noncomputable section
namespace GraphSpectrum.Duality

def same : Setoid Graph where
  r := Graph.Equivalent
  iseqv := ⟨fun G => ⟨Graph.Compare.refl G, Graph.Compare.refl G⟩,
    fun h => ⟨h.2,h.1⟩, fun h k => ⟨h.1.trans k.1,k.2.trans h.2⟩⟩

abbrev Point := Quotient same
def point : Graph → Point := Quotient.mk same

theorem eqv {G H : Graph} (h : G.Equivalent H) : point G = point H :=
  Quotient.sound h

instance : Zero Point := ⟨point (Graph.edgeless 0)⟩
instance : One Point := ⟨point (Graph.edgeless 1)⟩
instance : Add Point := ⟨Quotient.map₂ Graph.add (by
  intro X Y h A B k
  exact ⟨h.1.add_mono k.1, h.2.add_mono k.2⟩)⟩
instance : Mul Point := ⟨Quotient.map₂ Graph.strong (by
  intro X Y h A B k
  exact ⟨h.1.strong_mono k.1, h.2.strong_mono k.2⟩)⟩

instance : CommSemiring Point where
  nsmul := nsmulRec
  natCast n := point (Graph.edgeless n)
  natCast_succ n := eqv (Graph.edgeless_add n 1)
  add_assoc a b c := Quotient.inductionOn₃ a b c fun X Y Z => eqv (X.add_assoc Y Z)
  add_comm a b := Quotient.inductionOn₂ a b fun X Y => eqv (X.add_comm Y)
  add_zero a := Quotient.inductionOn a fun X => eqv X.add_zero
  zero_add a := Quotient.inductionOn a fun X =>
    (eqv ((Graph.edgeless 0).add_comm X)).trans (eqv X.add_zero)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun X Y Z => eqv (X.strong_assoc Y Z)
  mul_comm a b := Quotient.inductionOn₂ a b fun X Y => eqv (X.strong_comm Y)
  mul_zero a := Quotient.inductionOn a fun X => eqv X.strong_zero
  zero_mul a := Quotient.inductionOn a fun X =>
    (eqv ((Graph.edgeless 0).strong_comm X)).trans (eqv X.strong_zero)
  mul_one a := Quotient.inductionOn a fun X => eqv X.strong_one
  one_mul a := Quotient.inductionOn a fun X =>
    (eqv ((Graph.edgeless 1).strong_comm X)).trans (eqv X.strong_one)
  left_distrib a b c := Quotient.inductionOn₃ a b c fun X Y Z => eqv (X.strong_add Y Z)
  right_distrib a b c := Quotient.inductionOn₃ a b c fun X Y Z =>
    (eqv ((X.add Y).strong_comm Z)).trans <| (eqv (Z.strong_add X Y)).trans <|
      congrArg₂ (· + ·) (eqv (Z.strong_comm X)) (eqv (Z.strong_comm Y))

instance : LE Point := ⟨Quotient.lift₂ Graph.Compare (by
  intro X Y A B h k
  exact propext ⟨fun i => h.2.trans (i.trans k.1), fun i => h.1.trans (i.trans k.2)⟩)⟩

instance : PartialOrder Point where
  le_refl a := Quotient.inductionOn a Graph.Compare.refl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ => Graph.Compare.trans
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h k => eqv ⟨h,k⟩

theorem point_ne_zero {G : Graph} : point G ≠ 0 ↔ Nonempty G.V := by
  constructor
  · intro h
    apply Fintype.card_pos_iff.1
    by_contra! hem
    have hc : G.card = 0 := Nat.eq_zero_of_le_zero hem
    have ht := G.le_edgeless
    rw [hc] at ht
    exact h (eqv ⟨ht, G.zero_le⟩)
  · intro h he
    have h₁ : (1 : Point) ≤ point G := Graph.one_le h
    rw [he] at h₁
    exact Nat.not_succ_le_zero 0 (Graph.edgeless_le_iff.1 h₁)

theorem laws : Laws Point where
  add := by
    intro x y u v
    induction x, y using Quotient.inductionOn₂ with | _ X Y =>
      induction u, v using Quotient.inductionOn₂ with | _ U V =>
        exact fun h k => Graph.Compare.add_mono h k
  mul := by
    intro x y h z
    induction x, y, z using Quotient.inductionOn₃ with | _ X Y Z =>
      exact (Graph.Compare.refl Z).strong_mono h
  bot x := Quotient.inductionOn x Graph.zero_le
  bound x := Quotient.inductionOn x fun X => ⟨X.card, X.le_edgeless⟩
  nat h := Graph.edgeless_le_iff.1 h
  unit x := Quotient.inductionOn x fun _ h => Graph.one_le (point_ne_zero.1 h)

theorem spectral_pullback {p q : Point} (h : ¬ aug p q 1 0) :
    ∃ f ∈ spectrum, ∀ X Y, aug p q (point X) (point Y) → f X ≤ f Y := by
  obtain ⟨f, hf, hm⟩ := spectral (data laws h)
  have hz : f 0 = 0 := by simpa using state_nat hf 0
  refine ⟨fun X => f (point X), ⟨⟨?_, hf.1, fun X Y => hf.2.1 (point X) (point Y), ?_⟩, fun X Y => hm (point X) (point Y)⟩,
    fun X Y => hf.2.2 _ _⟩
  · intro X
    exact hz.ge.trans (hf.2.2 _ _ (aug_of_le (laws.bot (point X)) p q))
  · intro X Y hxy
    exact hf.2.2 _ _ (aug_of_le (show point X ≤ point Y from hxy) p q)

theorem below_tau {U V : Graph} (hv : Nonempty V.V) {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hlt : (a : ℝ) / b < sInf (catalystRatios U V)) :
    ∃ f ∈ spectrum, ∀ Z, a * f (V.strong Z) ≤ b * f (U.strong Z) := by
  have bound : BddBelow (catalystRatios U V) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i,j,z,_,_,_,_,rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h : ¬ aug (b*point U) (a*point V) 1 0 := by
    apply strict laws (point_ne_zero.2 hv) ha hb hlt
    intro i j z
    induction z using Quotient.inductionOn with | _ Z =>
      intro hi hj hz hc
      exact csInf_le bound ⟨i, j, Z, hi, hj, point_ne_zero.1 hz, hc, rfl⟩
  obtain ⟨f, hf, hcomp⟩ := spectral_pullback h
  refine ⟨f,hf,?_⟩
  intro Z
  have fs : IsSpectral f := hf
  rw [← fs.copies, ← fs.copies]
  apply hcomp
  have hp := aug_price (b*point U) (a*point V) (point Z)
  rw [mul_assoc, mul_assoc] at hp
  exact hp

end GraphSpectrum.Duality
