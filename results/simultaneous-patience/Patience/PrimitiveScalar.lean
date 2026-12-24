module
public import Patience.PrimitiveGaussian
public import Patience.PrimitiveDisjoint

/-! # Closed-form subspace concentration with the sharp uniform term -/

namespace Patience.Primitive
open Matrix FiniteLaw

/-- At most two nonzero centered residues per positive distance, even for p=2. -/
private def classEmbedding (p : ℕ) [NeZero p] :
    {z : ZMod p // z ≠ 0} ↪ Fin p × Bool where
  toFun := fun ⟨z,hz⟩ => ⟨⟨z.valMinAbs.natAbs-1,by
    have := ZMod.natAbs_valMinAbs_le z
    have := Nat.pos_of_ne_zero (NeZero.ne p)
    omega⟩,decide (z.valMinAbs < 0)⟩
  inj' := by
    rintro ⟨z,hz⟩ ⟨w,hw⟩ he
    have hm := congrArg (fun x : Fin p × Bool => x.1.val) he
    have hs := congrArg Prod.snd he
    change z.valMinAbs.natAbs-1 = w.valMinAbs.natAbs-1 at hm
    change decide (z.valMinAbs < 0) = decide (w.valMinAbs < 0) at hs
    have hz' := mt (ZMod.valMinAbs_eq_zero z).mp hz
    have hw' := mt (ZMod.valMinAbs_eq_zero w).mp hw
    have hsign : (z.valMinAbs < 0 ↔ w.valMinAbs < 0) := decide_eq_decide.mp hs
    apply Subtype.ext
    apply ZMod.injective_valMinAbs
    change z.valMinAbs = w.valMinAbs
    omega

private theorem sum_exp_le (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∑ j : Fin n, Real.exp (-a*((j:ℝ)+1)) ≤ 1/a := by
  have h : ∀ n : ℕ, a * ∑ j ∈ Finset.range n, Real.exp (-a*((j:ℝ)+1)) ≤
      1-Real.exp (-a*(n:ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ k hk =>
      rw [Finset.sum_range_succ,mul_add,Nat.cast_succ]
      have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a)
        (Real.exp_nonneg (-a*((k:ℝ)+1)))
      rw [← Real.exp_add,show a+-a*((k:ℝ)+1)=-a*(k:ℝ) by ring] at e
      linarith
  rw [Fin.sum_univ_eq_sum_range (fun i => Real.exp (-a*((i:ℝ)+1))) n,le_div_iff₀ ha]
  linarith [h n,Real.exp_pos (-a*(n:ℝ))]

private theorem tail_weight {p l : ℕ} [NeZero p] (z : ZMod p) (u : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1/2) (a : ℝ) (ha : a=2*Real.sqrt (u*l)/(p:ℝ)) :
    (bernMagnitude u z)^l ≤ Real.exp 1 * Real.exp (-a*z.valMinAbs.natAbs) := by
  have hG := pow_le_pow_left₀ (norm_nonneg _) (bernMagnitude_gaussian z u hu.le hu') l
  rw [← Real.exp_natCast_mul] at hG
  refine hG.trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hsq := Real.sq_sqrt (show 0 ≤ u*(l:ℝ) by positivity)
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hh : (l:ℝ)*(-4*u*(z.valMinAbs.natAbs/(p:ℝ))^2) = -(a*z.valMinAbs.natAbs)^2 := by
    rw [ha]; field_simp; rw [mul_comm (l:ℝ) u, hsq]; ring
  rw [hh]; nlinarith [sq_nonneg (a*z.valMinAbs.natAbs-1/2)]

/-- The centered Gaussian moment includes exactly one zero residue. The remaining
residues inject into two one-sided tails; telescoping bounds each by 1/a. -/
public theorem scalar_moment_bound {p l : ℕ} [NeZero p] (hl : 0 < l) (u : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1/2) :
    (∑ z : ZMod p, (bernMagnitude u z)^l) / (p:ℝ) ≤ 1/(p:ℝ)+Real.exp 1/Real.sqrt (u*l) := by
  classical
  let a : ℝ := 2*Real.sqrt (u*l)/(p:ℝ)
  have hp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hlr : (0:ℝ) < l := by exact_mod_cast hl
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : 0 < Real.sqrt (u*l) := Real.sqrt_pos.mpr (mul_pos hu hlr)
  let E := classEmbedding p
  let f := fun z : ZMod p => (bernMagnitude u z)^l
  let G := fun t : Fin p × Bool => Real.exp 1 * Real.exp (-a*((t.1:ℝ)+1))
  have wn (z : {z : ZMod p // z ≠ 0}) : f z ≤ G (E z) := by
    have hz' := mt (ZMod.valMinAbs_eq_zero z.val).mp z.property
    have hm : z.val.valMinAbs.natAbs - 1 + 1 = z.val.valMinAbs.natAbs := by omega
    have he : (((E z).1.val : ℝ)+1) = (z.val.valMinAbs.natAbs:ℝ) := by
      change ((z.val.valMinAbs.natAbs-1:ℕ):ℝ)+1 = _
      exact_mod_cast hm
    dsimp only [G]
    change f z ≤ Real.exp 1 * Real.exp (-a*((((E z).1.val:ℝ))+1))
    rw [show (((E z).1.val:ℝ)+1) = (z.val.valMinAbs.natAbs:ℝ) by exact he]
    exact tail_weight z.val u hu hu' a rfl
  have hb : (∑ z : {z : ZMod p // z ≠ 0}, f z) ≤ ∑ t, G t :=
    Finset.sum_le_sum_of_injOn E E.injective.injOn (Finset.subset_univ _)
      (fun z _ => wn z) (fun t _ _ => by dsimp [G]; positivity)
  have hg : (∑ t, G t) = 2*Real.exp 1*(∑ j : Fin p, Real.exp (-a*((j:ℝ)+1))) := by
    rw [Fintype.sum_prod_type]
    simp only [G,Fintype.sum_bool,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  have hf : f 0 = 1 := by simp [f,bernMagnitude]
  have he := Finset.sum_erase_add Finset.univ f (Finset.mem_univ (0:ZMod p))
  rw [Finset.sum_subtype (F := (inferInstance : Fintype {z : ZMod p // z ≠ 0})) _ (fun z : ZMod p => show z ∈ Finset.univ.erase 0 ↔ z ≠ 0 by simp), hf] at he
  change (∑ z, f z)/_ ≤ _
  rw [← he]
  rw [hg] at hb
  have ht := mul_le_mul_of_nonneg_left (sum_exp_le a ha p) (show 0 ≤ 2*Real.exp 1 by positivity)
  have h2 : 2*Real.exp 1*(1/a) = p*(Real.exp 1/Real.sqrt (u*l)) := by
    dsimp [a]; field_simp
  rw [h2] at ht
  rw [div_le_iff₀ hp]
  rw [add_mul,div_mul_cancel₀ _ hp.ne']
  simpa [mul_comm,add_comm] using add_le_add_right (hb.trans ht) 1

/-- Equation (concen) for deterministic shifts and arbitrary signed modular
increments. The hypothesis is the minimum support of row combinations, not a
probability estimate or an assumed collection of independent subspace events. -/
public theorem supported_subspace_concentration {p d h g l : ℕ} [Fact p.Prime]
    (hl : 0 < l) (shift : Fin d → ZMod p) (C : Matrix (Fin d) (Fin h) (ZMod p))
    (hmin : ∀ v : Fin d → ZMod p, v ≠ 0 →
      g ≤ (Finset.univ.filter fun j => (v ᵥ* C) j ≠ 0).card)
    (hbudget : ∀ j < l, j*d < g) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/2) :
    (bits (Fin h) u hu.le (by linarith)).prob (fun x => sumIncrements shift C x = 0) ≤
      (1/(p:ℝ)+Real.exp 1/Real.sqrt (u*l))^d := by
  obtain ⟨B,hB,hd⟩ := disjoint_bases C hmin l hbudget
  refine (subspace_scalar_moment hl shift C B hB hd u hu.le (by linarith)).trans ?_
  apply pow_le_pow_left₀ _ (scalar_moment_bound hl u hu hu')
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _

end Patience.Primitive
