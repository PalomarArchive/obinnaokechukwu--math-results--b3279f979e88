module

public import GraphSpectrum.Basic

@[expose] public section

/-!
# Arithmetic of comparisons

§2 and Appendix A. Relabellings are proved with explicit bijections.
We use mutual comparison when a literal equality of graph records
would require identifying distinct vertex types.
-/
noncomputable section
namespace GraphSpectrum
namespace Graph

variable {G H K L : Graph}

@[refl] theorem Compare.refl (G : Graph) : G ≼ G := ⟨id, fun _ _ => id⟩

theorem Compare.trans (h : G ≼ H) (i : H ≼ K) : G ≼ K := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := i
  exact ⟨g ∘ f, fun x y a => hf x y (hg _ _ a)⟩

instance : Trans Graph.Compare Graph.Compare Graph.Compare := ⟨Compare.trans⟩

theorem Compare.add_mono (h : G ≼ H) (i : K ≼ L) : G.add K ≼ H.add L := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := i
  refine ⟨Sum.map f g, ?_⟩
  rintro (x|x) (y|y) <;> simp
  · exact hf _ _
  · exact hg _ _

theorem Compare.strong_mono (h : G ≼ H) (i : K ≼ L) : G.strong K ≼ H.strong L := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := i
  refine ⟨Prod.map f g, fun x y hxy => ?_⟩
  have hr := (conf_strong (G := H) (H := L) _ _).mp hxy
  exact (conf_strong (G := G) (H := K) x y).mpr ⟨hf _ _ hr.1, hg _ _ hr.2⟩

theorem Compare.power_mono (h : G ≼ H) (n : ℕ) : G.power n ≼ H.power n := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun x => f ∘ x, fun x y hxy => ?_⟩
  exact (conf_power (G := G) x y).mpr fun i =>
    hf _ _ ((conf_power (G := H) (n := n) _ _).mp hxy i)

theorem Compare.copies_mono (h : G ≼ H) (m : ℕ) : G.copies m ≼ H.copies m :=
  (Compare.refl (edgeless m)).strong_mono h

theorem compare_iff_compl_hom (G H : Graph) :
    G ≼ H ↔ Nonempty (G.graphᶜ.Hom H.graphᶜ) := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨⟨f, fun {x y} hxy => ?_⟩⟩
    simp only [SimpleGraph.compl_adj] at hxy ⊢
    have n : ¬ H.conf (f x) (f y) := fun h => (hf x y h).elim hxy.1 hxy.2
    exact not_or.mp n
  · rintro ⟨f⟩
    refine ⟨f, fun x y hxy => ?_⟩
    by_contra hn
    have h := f.map_rel' ((SimpleGraph.compl_adj G.graph x y).2 (not_or.mp hn))
    exact hxy.elim ((SimpleGraph.compl_adj _ _ _).mp h).1 ((SimpleGraph.compl_adj _ _ _).mp h).2

@[refl] theorem Equivalent.refl (G : Graph) : Equivalent G G := ⟨.refl _, .refl _⟩

@[symm] theorem Equivalent.symm (h : Equivalent G H) : Equivalent H G := ⟨h.2,h.1⟩

theorem Equivalent.trans (h : Equivalent G H) (i : Equivalent H K) : Equivalent G K :=
  ⟨h.1.trans i.1, i.2.trans h.2⟩

instance : Trans Graph.Equivalent Graph.Equivalent Graph.Equivalent := ⟨Equivalent.trans⟩

theorem Equivalent.strong (h : Equivalent G H) (i : Equivalent K L) :
    Equivalent (G.strong K) (H.strong L) := ⟨h.1.strong_mono i.1, h.2.strong_mono i.2⟩

theorem Equivalent.add (h : Equivalent G H) (i : Equivalent K L) :
    Equivalent (G.add K) (H.add L) := ⟨h.1.add_mono i.1, h.2.add_mono i.2⟩

theorem equivalent_of_equiv (e : G.V ≃ H.V) (h : ∀ x y, G.conf x y ↔ H.conf (e x) (e y)) :
    Equivalent G H := by
  refine ⟨⟨e, fun x y => (h x y).mpr⟩, ⟨e.symm, ?_⟩⟩
  intro x y hxy
  simpa only [e.apply_symm_apply] using (h _ _).mp hxy

theorem equivalent_of_iso (e : G.graph ≃g H.graph) : Equivalent G H := by
  apply equivalent_of_equiv e.toEquiv
  intro x y
  exact or_congr e.injective.eq_iff.symm e.map_rel_iff.symm

theorem le_edgeless (G : Graph) : G ≼ edgeless G.card := by
  let e := Fintype.equivFin G.V
  exact ⟨e, fun x y h => .inl (e.injective ((conf_edgeless _ _).mp h))⟩

theorem one_le (h : Nonempty G.V) : edgeless 1 ≼ G := by
  obtain ⟨v⟩ := h
  exact ⟨fun _ => v, fun x y _ => .inl (Subsingleton.elim (α := Fin 1) x y)⟩

theorem zero_le (G : Graph) : edgeless 0 ≼ G :=
  ⟨Fin.elim0, fun x => Fin.elim0 x⟩

theorem edgeless_le_iff {m n : ℕ} : edgeless m ≼ edgeless n ↔ m ≤ n := by
  constructor
  · rintro ⟨f,hf⟩
    have hi : Function.Injective f := fun x y h => (conf_edgeless _ _).mp (hf x y (.inl h))
    simpa using Fintype.card_le_of_injective (show Fin m → Fin n from f) hi
  · intro h
    exact ⟨Fin.castLE h, fun _ _ hxy => .inl (Fin.castLE_injective h
      ((conf_edgeless _ _).mp hxy))⟩

theorem add_comm (G H : Graph) : Equivalent (G.add H) (H.add G) :=
  equivalent_of_iso (SimpleGraph.Iso.sumComm (G := G.graph) (H := H.graph))

theorem add_assoc (G H K : Graph) : Equivalent ((G.add H).add K) (G.add (H.add K)) :=
  equivalent_of_iso (SimpleGraph.Iso.sumAssoc (G := G.graph) (H := H.graph) (I := K.graph))

theorem add_zero (G : Graph) : Equivalent (G.add (edgeless 0)) G := by
  apply equivalent_of_equiv (Equiv.sumEmpty G.V (Fin 0))
  rintro (x|x) (y|y)
  · exact conf_add_ll _ _
  · exact Fin.elim0 y
  · exact Fin.elim0 x
  · exact Fin.elim0 x

theorem strong_comm (G H : Graph) : Equivalent (G.strong H) (H.strong G) := by
  apply equivalent_of_equiv (Equiv.prodComm G.V H.V)
  intro x y
  exact (conf_strong (G := G) (H := H) x y).trans
    (and_comm.trans (conf_strong (G := H) (H := G) (x.2,x.1) (y.2,y.1)).symm)

theorem strong_assoc (G H K : Graph) :
    Equivalent ((G.strong H).strong K) (G.strong (H.strong K)) := by
  apply equivalent_of_equiv (Equiv.prodAssoc G.V H.V K.V)
  intro x y
  exact (conf_strong (G := G.strong H) (H := K) x y).trans
    ((and_congr_left' (conf_strong (G := G) (H := H) x.1 y.1)).trans (and_assoc.trans
    ((and_congr_right' (conf_strong (G := H) (H := K) (x.1.2,x.2) (y.1.2,y.2)).symm).trans
      (conf_strong (G := G) (H := H.strong K) (x.1.1,x.1.2,x.2) (y.1.1,y.1.2,y.2)).symm)))

theorem strong_zero (G : Graph) : Equivalent (G.strong (edgeless 0)) (edgeless 0) :=
  ⟨⟨fun x => x.2, fun x => Fin.elim0 x.2⟩, zero_le _⟩

theorem strong_one (G : Graph) : Equivalent (G.strong (edgeless 1)) G := by
  apply equivalent_of_equiv (Equiv.prodUnique G.V (Fin 1))
  intro x y
  refine (conf_strong (G := G) (H := edgeless 1) x y).trans (and_iff_left ?_)
  exact Or.inl (Subsingleton.elim (α := Fin 1) x.2 y.2)

theorem strong_add (G H K : Graph) :
    Equivalent (G.strong (H.add K)) ((G.strong H).add (G.strong K)) := by
  refine equivalent_of_equiv (Equiv.prodSumDistrib G.V H.V K.V) ?_
  rintro ⟨x,u|u⟩ ⟨y,v|v⟩
  · exact (conf_strong _ _).trans ((and_congr Iff.rfl (conf_add_ll (H := K) u v)).trans
      ((conf_strong (G := G) (H := H) (x,u) (y,v)).symm.trans
        (conf_add_ll (G := G.strong H) (H := G.strong K) _ _).symm))
  · exact iff_of_false (fun h => not_conf_add_lr u v ((conf_strong _ _).mp h).2)
      (not_conf_add_lr (G := G.strong H) (H := G.strong K) (x,u) (y,v))
  · exact iff_of_false (fun h => not_conf_add_rl u v ((conf_strong _ _).mp h).2)
      (not_conf_add_rl (G := G.strong H) (H := G.strong K) (x,u) (y,v))
  · exact (conf_strong _ _).trans ((and_congr Iff.rfl (conf_add_rr (G := H) u v)).trans
      ((conf_strong (G := G) (H := K) (x,u) (y,v)).symm.trans
        (conf_add_rr (G := G.strong H) (H := G.strong K) _ _).symm))

theorem edgeless_add (m n : ℕ) : Equivalent (edgeless (m+n)) ((edgeless m).add (edgeless n)) := by
  apply Equivalent.symm
  apply equivalent_of_equiv finSumFinEquiv
  intro x y
  refine Iff.trans ?_ ((conf_edgeless (finSumFinEquiv (m := m) (n := n) x)
    (finSumFinEquiv y)).trans finSumFinEquiv.injective.eq_iff).symm
  cases x <;> cases y <;> simp [conf, add, edgeless] <;> exact fun h => False.elim h

theorem edgeless_mul (m n : ℕ) :
    Equivalent (edgeless (m*n)) ((edgeless m).strong (edgeless n)) := by
  apply Equivalent.symm
  apply equivalent_of_equiv finProdFinEquiv
  intro x y
  refine Iff.trans ?_ ((conf_edgeless (finProdFinEquiv (m := m) (n := n) x)
    (finProdFinEquiv y)).trans finProdFinEquiv.injective.eq_iff).symm
  exact (conf_strong (G := edgeless m) (H := edgeless n) x y).trans
    ((and_congr (conf_edgeless _ _) (conf_edgeless _ _)).trans Prod.ext_iff.symm)

theorem power_succ (G : Graph) (n : ℕ) :
    Equivalent (G.power (n + 1)) (G.strong (G.power n)) := by
  apply Equivalent.symm
  apply equivalent_of_equiv (Fin.consEquiv (n := n) fun _ => G.V)
  intro x y
  refine (conf_strong (G := G) (H := G.power n) x y).trans ?_
  refine Iff.trans ?_ (conf_power (G := G) (n := n + 1) (Fin.cons x.1 x.2) (Fin.cons y.1 y.2)).symm
  refine (and_congr_right' (conf_power (G := G) x.2 y.2)).trans ?_
  rw [Fin.forall_fin_succ]
  exact Iff.rfl

theorem power_zero (G : Graph) : Equivalent (G.power 0) (edgeless 1) := by
  refine ⟨⟨fun _ => (0 : Fin 1), ?_⟩, one_le ⟨Fin.elim0⟩⟩
  intro x y _
  exact .inl (funext fun i => Fin.elim0 i)

theorem copies_zero (G : Graph) : Equivalent (G.copies 0) (edgeless 0) :=
  (strong_comm _ _).trans (strong_zero G)

theorem copies_one (G : Graph) : Equivalent (G.copies 1) G :=
  (strong_comm _ _).trans (strong_one G)

theorem copies_add (G : Graph) (m n : ℕ) :
    Equivalent (G.copies (m + n)) ((G.copies m).add (G.copies n)) :=
  (strong_comm _ _).trans (((Equivalent.refl G).strong (edgeless_add m n)).trans
    ((strong_add _ _ _).trans ((strong_comm _ _).add (strong_comm _ _))))

theorem copies_mul (G : Graph) (m n : ℕ) :
    Equivalent (G.copies (m * n)) ((G.copies n).copies m) :=
  ((edgeless_mul m n).strong (.refl G)).trans (strong_assoc _ _ _)

theorem lex_le_strong (G H : Graph) : G.lex H ≼ G.strong H := by
  refine ⟨id, fun x y h => ?_⟩
  apply (conf_lex (G := G) (H := H) x y).mpr
  obtain ⟨h₁,h₂⟩ := (conf_strong (G := G) (H := H) x y).mp h
  exact h₁.elim (fun e => .inr ⟨e,h₂⟩) .inl

theorem blowup_le_copies (G : Graph) (m : ℕ) : G.blowup m ≼ G.copies m :=
  (lex_le_strong _ _).trans (strong_comm _ _).1

end Graph

namespace IsState
variable {f : Graph → ℝ} (hf : IsState f)
include hf

theorem congr {G H : Graph} (e : G.Equivalent H) : f G = f H :=
  le_antisymm (hf.mono e.1) (hf.mono e.2)

theorem edgeless (n : ℕ) : f (Graph.edgeless n) = n := by
  induction n with
  | zero =>
    have h := hf.congr (Graph.edgeless_add 0 0)
    rw [hf.add, Nat.zero_add] at h
    simpa using (add_left_cancel (a := f (Graph.edgeless 0)) (by simpa using h.symm) :
      f (Graph.edgeless 0) = 0)
  | succ n ih =>
    rw [hf.congr (Graph.edgeless_add n 1), hf.add, ih, hf.unit, Nat.cast_succ]

theorem copies (G : Graph) (m : ℕ) : f (G.copies m) = m * f G := by
  induction m with
  | zero => rw [hf.congr G.copies_zero, hf.edgeless, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [hf.congr (G.copies_add n 1), hf.add, ih, hf.congr G.copies_one, Nat.cast_succ,
      add_mul, one_mul]

theorem le_card (G : Graph) : f G ≤ G.card :=
  (hf.mono G.le_edgeless).trans_eq (hf.edgeless _)

theorem one_le {G : Graph} (hG : Nonempty G.V) : 1 ≤ f G :=
  hf.unit.symm.trans_le (hf.mono (Graph.one_le hG))

theorem pos {G : Graph} (hG : Nonempty G.V) : 0 < f G :=
  zero_lt_one.trans_le (hf.one_le hG)

end IsState
end GraphSpectrum
