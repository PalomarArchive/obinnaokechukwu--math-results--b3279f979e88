module

public import GraphSpectrum.Capacity
public import GraphSpectrum.Reuse

@[expose] public section

/-!
# What independence numbers see

The two code constructions in §§2.3–3. Extend an independent set of
outer words by arbitrary inner words for the spectral lower bound.
For blow-ups with an auxiliary factor, extend an independent set in
the strong product by arbitrary tag words. The construction applies
to that code, not to the whole source graph.
-/

noncomputable section
namespace GraphSpectrum
namespace Graph

theorem inner_words (G H : Graph) (n : ℕ) :
    (H.power n).copies (G.power n).alpha ≼ (G.lex H).power n := by
  obtain ⟨e,he⟩ := (G.power n).edgeless_alpha_le
  refine ⟨fun a i => (e a.1 i, a.2 i), ?_⟩
  rintro ⟨s,u⟩ ⟨t,v⟩ h
  have hi (i : Fin n) : G.graph.Adj (e s i) (e t i) ∨ e s i = e t i ∧ H.conf (u i) (v i) :=
    (conf_lex (G := G) (H := H) _ _).mp ((conf_power (G := G.lex H) _ _).mp h i)
  have hst : s = t := (conf_edgeless _ _).mp (he s t
    ((conf_power (G := G) _ _).mpr fun i => (hi i).elim Or.inr (fun h' => .inl h'.1)))
  subst t
  exact (conf_copies (G := H.power n) _ _).mpr ⟨rfl,(conf_power (G := H) _ _).mpr
    (fun i => ((hi i).resolve_left (fun h' => h'.ne rfl)).2)⟩

theorem strong_power (G H : Graph) (n : ℕ) :
    ((G.strong H).power n).Equivalent ((G.power n).strong (H.power n)) := by
  induction n with
  | zero =>
    exact (power_zero _).trans (((strong_one _).symm).trans
      (G.power_zero.symm.strong H.power_zero.symm))
  | succ n ih =>
    exact (power_succ _ n).trans (((Equivalent.refl _).strong ih).trans
      ((strong_interchange _ _ _ _).trans
        ((G.power_succ n).symm.strong (H.power_succ n).symm)))

theorem copies_power (G : Graph) (m n : ℕ) :
    ((G.copies m).power n).Equivalent ((G.power n).copies (m ^ n)) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ((power_zero _).trans G.power_zero.symm).trans (copies_one _).symm
  | succ n ih =>
    rw [pow_succ']
    exact (power_succ _ n).trans (((Equivalent.refl _).strong ih).trans
      ((copies_product _ _ _ _).trans ((G.power_succ n).symm.copies _)))

theorem alpha_tag_extensions (G Y : Graph) (m n : ℕ) :
    m ^ n * ((G.power n).strong Y).alpha ≤ (((G.blowup m).power n).strong Y).alpha := by
  let A := (Fin n → Fin m) × Fin ((G.power n).strong Y).alpha
  have h : Fintype.card A ≤ (((G.blowup m).power n).strong Y).alpha := by
    obtain ⟨e, he⟩ := ((G.power n).strong Y).edgeless_alpha_le
    refine card_le_alpha_of_code (fun a : A => (fun i => ((e a.2).1 i,a.1 i), (e a.2).2)) ?_
    rintro ⟨u,s⟩ ⟨v,t⟩ h
    obtain ⟨h₁,h₂⟩ := (conf_strong (G := (G.blowup m).power n) (H := Y) _ _).mp h
    have hi (i : Fin n) : G.graph.Adj ((e s).1 i) ((e t).1 i) ∨
        ((e s).1 i,u i) = ((e t).1 i,v i) :=
      (conf_blowup (G := G) (m := m) _ _).mp ((conf_power (G := G.blowup m) _ _).mp h₁ i)
    have hst : s = t := by
      apply (conf_edgeless _ _).mp
      apply he
      refine (conf_strong (G := G.power n) (H := Y) _ _).mpr ⟨?_,h₂⟩
      exact (conf_power (G := G) _ _).mpr fun i =>
        (hi i).elim Or.inr (fun h' => .inl (congrArg (Prod.fst : G.V × Fin m → G.V) h'))
    subst t
    exact Prod.ext (funext (fun i => congrArg Prod.snd
      ((hi i).resolve_left (fun h' => h'.ne rfl)))) rfl
  simpa [A,Fintype.card_fun] using h

end Graph

theorem spectral_sandwich {f : Graph → ℝ} (hf : IsSpectral f) (G H : Graph) :
    G.capacity * f H ≤ f (G.lex H) ∧ f (G.lex H) ≤ f G * f H := by
  refine ⟨?_, (hf.mono (G.lex_le_strong H)).trans_eq (hf.mul G H)⟩
  by_cases hp : 0 < f H
  · apply (le_div_iff₀ hp).mp
    refine Graph.capacity_le_of_powers (div_nonneg (hf.nonneg _) hp.le) fun n _ => ?_
    rw [div_pow, le_div_iff₀ (pow_pos hp n)]
    simpa only [hf.copies,hf.power] using hf.mono (G.inner_words H n)
  · rw [(le_of_not_gt hp).antisymm (hf.nonneg H), mul_zero]
    exact hf.nonneg _

theorem independence_counts (G Y : Graph) {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n) :
    (((G.blowup m).power n).strong Y).alpha = m ^ n * ((G.power n).strong Y).alpha ∧
    (((G.copies m).power n).strong Y).alpha = m ^ n * ((G.power n).strong Y).alpha := by
  have hc := (((G.copies_power m n).strong (.refl Y)).trans (Graph.strong_assoc _ _ _)).alpha_eq
  have hcopies := hc.trans (Graph.alpha_copies ((G.power n).strong Y) (m^n))
  exact ⟨le_antisymm
    ((Graph.alpha_mono (((G.blowup_le_copies m).power_mono n).strong_mono (.refl Y))).trans_eq hcopies)
    (G.alpha_tag_extensions Y m n),hcopies⟩

def relativeAlpha (U V : Graph) : ℝ :=
  sSup {q | ∃ Y : Graph, Nonempty Y.V ∧ q = ((U.strong Y).alpha : ℝ) / (V.strong Y).alpha}

private theorem relative_one {U V : Graph}
    (h : ∀ Y : Graph, Nonempty Y.V → (U.strong Y).alpha = (V.strong Y).alpha ∧
      0 < (V.strong Y).alpha) : relativeAlpha U V = 1 := by
  have hq (Y : Graph) (hY : Nonempty Y.V) :
      ((U.strong Y).alpha : ℝ) / (V.strong Y).alpha = 1 := by
    rw [(h Y hY).1]
    exact div_self (by exact_mod_cast (h Y hY).2.ne')
  unfold relativeAlpha
  apply IsGreatest.csSup_eq
  refine ⟨⟨Graph.edgeless 1,⟨(0 : Fin 1)⟩,(hq _ ⟨(0 : Fin 1)⟩).symm⟩,?_⟩
  rintro _ ⟨Y,hY,rfl⟩
  exact (hq Y hY).le

theorem relative_independence {G : Graph} (hG : Nonempty G.V)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    relativeAlpha ((G.blowup m).power n) ((G.copies m).power n) = 1 ∧
    relativeAlpha ((G.copies m).power n) ((G.blowup m).power n) = 1 := by
  have hpos (Y : Graph) (hY : Nonempty Y.V) : 0 < m ^ n * ((G.power n).strong Y).alpha :=
    Nat.mul_pos (pow_pos hm _) (Graph.one_le_alpha ⟨(fun _ => hG.some,hY.some)⟩)
  constructor <;> apply relative_one <;> intro Y hY <;>
    rw [(independence_counts G Y hm hn).1,(independence_counts G Y hm hn).2] <;>
    exact ⟨rfl,hpos Y hY⟩

private theorem capacity_scaled {U V : Graph} {m : ℕ} (hm : 0 < m)
    (h : ∀ n : ℕ, 0 < n → (U.power n).alpha = m^n * (V.power n).alpha) :
    U.capacity = m * V.capacity := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  apply le_antisymm
  · refine Graph.capacity_le_of_powers (mul_nonneg hp.le V.capacity_nonneg) fun n hn => ?_
    rw [h n hn, Nat.cast_mul, Nat.cast_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (V.alpha_power_le_capacity_pow n) (pow_pos hp _).le
  · rw [mul_comm, ← le_div_iff₀ hp]
    refine Graph.capacity_le_of_powers (div_nonneg U.capacity_nonneg hp.le) fun n hn => ?_
    rw [div_pow, le_div_iff₀ (pow_pos hp n), mul_comm]
    simpa only [h n hn, Nat.cast_mul,Nat.cast_pow] using U.alpha_power_le_capacity_pow n

theorem capacity_counts (G Z : Graph) {m : ℕ} (hm : 0 < m) :
    ((G.blowup m).strong Z).capacity = m * (G.strong Z).capacity ∧
    ((G.copies m).strong Z).capacity = m * (G.strong Z).capacity := by
  constructor <;> apply capacity_scaled hm <;> intro n hn <;>
    rw [(Graph.strong_power _ _ _).alpha_eq,(Graph.strong_power _ _ _).alpha_eq]
  · exact (independence_counts G (Z.power n) hm hn).1
  · exact (independence_counts G (Z.power n) hm hn).2

end GraphSpectrum
