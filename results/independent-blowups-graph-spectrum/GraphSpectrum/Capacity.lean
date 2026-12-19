module

public import GraphSpectrum.Codes

@[expose] public section

/-!
# Shannon capacity and code powers

The supremum in §1 is over strictly positive lengths. We justify its
boundedness without appealing to any spectral point, then prove both
directions of the code-size comparison used below.
-/

noncomputable section
namespace GraphSpectrum
namespace Graph

variable {G H : Graph}

theorem power_one (G : Graph) : (G.power 1).Equivalent G :=
  (G.power_succ 0).trans (((Equivalent.refl G).strong G.power_zero).trans G.strong_one)

theorem power_add (G : Graph) (m n : ℕ) :
    (G.power (m+n)).Equivalent ((G.power m).strong (G.power n)) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    exact ((((G.power_zero.strong (.refl _)).trans (strong_comm _ _)).trans
      (strong_one _))).symm
  | succ m ih =>
    rw [Nat.succ_add]
    exact (G.power_succ _).trans (((Equivalent.refl G).strong ih).trans
      ((strong_assoc _ _ _).symm.trans ((G.power_succ m).symm.strong (.refl _))))

theorem power_mul (G : Graph) (m n : ℕ) :
    (G.power (m*n)).Equivalent ((G.power m).power n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    exact G.power_zero.trans (power_zero _).symm
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    exact (G.power_add _ _).trans (((Equivalent.refl _).strong ih).trans
      (power_succ _ _).symm)

theorem root_le_of_pow_le {a r : ℝ} {n : ℕ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hn : 0 < n)
    (h : a ≤ r ^ n) : a ^ (1 / (n : ℝ)) ≤ r := by
  apply le_of_pow_le_pow_left₀ hn.ne' hr
  rw [one_div, Real.rpow_inv_natCast_pow ha hn.ne']
  exact h

theorem capacity_le_of_powers {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n : ℕ, 0 < n → ((G.power n).alpha : ℝ) ≤ r ^ n) : G.capacity ≤ r := by
  refine csSup_le ⟨_, 1, Nat.one_pos, rfl⟩ ?_
  rintro _ ⟨n,hn,rfl⟩
  exact root_le_of_pow_le (Nat.cast_nonneg _) hr hn (h n hn)

theorem root_le_capacity (G : Graph) (n : ℕ) (hn : 0 < n) :
    ((G.power n).alpha : ℝ) ^ (1 / (n : ℝ)) ≤ G.capacity := by
  unfold capacity
  refine le_csSup ⟨(G.card : ℝ), ?_⟩ ⟨n,hn,rfl⟩
  rintro _ ⟨m,hm,rfl⟩
  refine root_le_of_pow_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) hm ?_
  exact_mod_cast (G.power m).alpha_le_card.trans_eq (G.card_power m)

theorem alpha_le_capacity (G : Graph) : (G.alpha : ℝ) ≤ G.capacity := by
  simpa only [G.power_one.alpha_eq, Nat.cast_one, div_one, Real.rpow_one] using
    G.root_le_capacity 1 Nat.one_pos

theorem capacity_nonneg (G : Graph) : 0 ≤ G.capacity :=
  (Nat.cast_nonneg _).trans G.alpha_le_capacity

theorem alpha_power_le_capacity_pow (G : Graph) (n : ℕ) :
    ((G.power n).alpha : ℝ) ≤ G.capacity ^ n := by
  by_cases hn : n = 0
  · subst n
    rw [G.power_zero.alpha_eq, alpha_edgeless, Nat.cast_one, pow_zero]
  · have h := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (G.root_le_capacity n (Nat.pos_of_ne_zero hn)) n
    rw [one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn] at h
    exact h

theorem one_le_capacity (hG : Nonempty G.V) : 1 ≤ G.capacity :=
  le_trans (by exact_mod_cast one_le_alpha hG : (1 : ℝ) ≤ G.alpha) G.alpha_le_capacity

theorem capacity_pos (hG : Nonempty G.V) : 0 < G.capacity :=
  zero_lt_one.trans_le (one_le_capacity hG)

theorem capacity_mono (h : G ≼ H) : G.capacity ≤ H.capacity := by
  refine capacity_le_of_powers H.capacity_nonneg fun n _ => ?_
  exact le_trans (Nat.cast_le.mpr (alpha_mono (h.power_mono n))) (H.alpha_power_le_capacity_pow n)

theorem Equivalent.capacity_eq (h : G.Equivalent H) : G.capacity = H.capacity :=
  le_antisymm (capacity_mono h.1) (capacity_mono h.2)

end Graph

theorem IsSpectral.capacity_le {f : Graph → ℝ} (hf : IsSpectral f) (G : Graph) :
    G.capacity ≤ f G := by
  refine Graph.capacity_le_of_powers (hf.nonneg G) fun n _ => ?_
  exact (hf.alpha_le _).trans_eq (hf.power G n)

end GraphSpectrum
