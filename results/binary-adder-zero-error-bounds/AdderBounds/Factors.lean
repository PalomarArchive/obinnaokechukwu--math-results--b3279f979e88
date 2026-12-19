module

public import AdderBounds.Normalization

@[expose] public section

/-! # Both finite gain inequalities on actual regular graphs
No sign assumption on the gain itself is required.
-/
noncomputable section
open Real Finset
namespace AdderBounds.Graph.Config
variable {d L K : ℕ} {p : ℝ}

theorem full_retention (d : ℕ) : Q d 1 1 = central d := by
  rw [Q,sum_eq_single d]
  · simp
  · intro i hi hne
    have h : i < d := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hne
    simp [zero_pow (Nat.sub_pos_of_lt h).ne']
  · simp

variable {β : ℝ} {ν : ℕ}

private theorem retain_pos (d ν : ℕ) (hb : 0≤β) (hb' : β≤1) : 0 < Q d β ν := by
  rcases hb.eq_or_lt with he|hp
  · subst β
    rw [Q,sum_eq_single 0]
    · norm_num [central,binMass]
    · intro i _ h
      simp [zero_pow h]
    · simp
  exact Q_pos d ν hp hb'

private theorem price (hd : 2≤d) (hK : 2≤K) (hL : K≤L) (hp : 0<p) (hp' : p≤1)
    {q : ℝ} (_hq : 0<q) :
    single L d K p q ≤ logb 2 (p^(2*K-1) * Z L d K) + logb 2 (q^(2*L)) := by
  rw [single,logb_pow,Nat.cast_mul,Nat.cast_ofNat]
  exact add_le_add_left (forest_log hd hK hL hp hp') _

private theorem divide {A B C D M : ℝ} (hm : 0 < M) (h : M*A-B ≤ C) (h' : C≤D) :
    A-B/M ≤ D/M := by
  rw [le_div_iff₀ hm,sub_mul,div_mul_cancel₀ _ hm.ne',mul_comm A M]
  exact h.trans h'

theorem gain_one (hd : 2≤d) (hK : 2≤K) (hL : K≤L) (hp : 0<p) (hp' : p≤1)
    (hb : 0≤β) (hb' : β≤1) :
    let M := L*d
    let q := Q d β ν
    ∃ σ : Equiv.Perm (Ends L d),
      G d (K/(L:ℝ)) p q - 6*bit (M+1)/M ≤
        logb 2 (growth (regular σ) p * q^(2*L)) / M := by
  intro M q
  have hq : 0 < q := retain_pos d ν hb hb'
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hz := Z_pos hd hK hL
  obtain ⟨σ,hσ⟩ := exists_regular hd hK hL hp.le
  refine ⟨σ,divide hM ?_ (Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_right hσ (pow_pos hq (2*L)).le))⟩
  rw [Real.logb_mul (by positivity) (by positivity)]
  exact (normalize_single hd hK hL hp q).symm.le.trans (price hd hK hL hp hp' hq)

theorem gain_pair (hd : 2≤d) (hK : 2≤K) (hL : K≤L) (hp : 0<p) (hp' : p≤1)
    (hm : 4*K≤L*d) (hb : 0≤β) (hb' : β≤1) :
    let M := L*d
    let q := Q d β ν
    ∃ a b : Ends L d → Edge (Fin L ⊕ Fin L),
      (∀ v, (incident a univ v).card=d) ∧ (∀ v, (incident b univ v).card=d) ∧
      J d (K/(L:ℝ)) p q - 13*bit (M+1)/M ≤
        logb 2 (pairWeight a b p * (q^(2*L))^2) / M := by
  intro M q
  have hq : 0 < q := retain_pos d ν hb hb'
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hz := Z_pos hd hK hL
  obtain ⟨h₁,h₂⟩ := avoid_log (by omega : 2*(2*K)≤L*d)
  obtain ⟨a,b,ha,hb,h⟩ := pair_high hd hK hL hm hp.le
  refine ⟨a,b,ha,hb,divide hM ?_ (Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_right h (sq_nonneg (q^(2*L)))))⟩
  apply (normalize_pair hd hK hL hp hm q).symm.le.trans
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_mul (by positivity) h₁.ne',
    Real.logb_pow,Real.logb_pow 2 _ 2,Nat.cast_ofNat]
  linarith only [price hd hK hL hp hp' hq,h₂]

end AdderBounds.Graph.Config
