module

public import UniqueSums.Dyadic
public import Mathlib.Data.Finset.Sigma

@[expose] public section

/-! # Two-endpoint prefix allocation (Lemma 4.1)
Binary words are little-endian residues below 2^d. This treatment works for a
well-order with infinite predecessor sets: it never enumerates all predecessors.
If every word is blocked, choose one blocker per word; only finitely many are needed. -/

namespace UniqueSums
open scoped BigOperators Classical

private theorem find_prefix {ι : Type*} (d : ℕ) (e v : ι → ℕ) (P : ι → Prop)
    (hlen : ∀ b, P b → e b ≤ d)
    (hcost : ∀ T : Finset ι, (∀ b ∈ T, P b) → ∑ b ∈ T, ((2:ℝ)^e b)⁻¹ < 1) :
    ∃ w : Fin (2^d), ∀ b, P b → w.val % 2^e b ≠ v b := by
  classical
  by_contra! hn
  choose f hf1 hf2 using hn
  let T := Finset.univ.image f
  have hfT (w) : f w ∈ T := Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
  have hpT (b) (hb : b ∈ T) : P b := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hb; exact hf1 w
  let trg := T.sigma fun b => Finset.range (2^(d-e b))
  let enc (w : Fin (2^d)) : (b : ι) × ℕ := ⟨f w,w.val / 2^e (f w)⟩
  have H : (Finset.univ : Finset (Fin (2^d))).card ≤ trg.card := by
    apply Finset.card_le_card_of_injOn enc
    · intro w _
      apply Finset.mem_sigma.mpr
      refine ⟨hfT w, Finset.mem_range.mpr ?_⟩
      change w.val / 2^(e (f w)) < 2^(d - e (f w))
      apply (Nat.div_lt_iff_lt_mul (by positivity)).2
      rw [←pow_add,Nat.sub_add_cancel (hlen _ (hf1 w))]
      exact w.isLt
    · rintro w _ z _ he
      have ha := congrArg Sigma.fst he
      change f w = f z at ha
      have hb := congrArg (fun t : (_ : ι) × ℕ => t.snd) he
      change w.val/2^(e (f w))=z.val/2^(e (f z)) at hb
      have hw := hf2 w; have hz := hf2 z
      rw [ha] at hb hw
      have H := Nat.mod_add_div w.val (2^(e (f z)))
      have J := Nat.mod_add_div z.val (2^(e (f z)))
      rw [hw,hb] at H; rw [hz] at J
      exact Fin.ext (H.symm.trans J)
  simp only [trg,Finset.card_univ,Fintype.card_fin,Finset.card_sigma,Finset.card_range] at H
  have Hr : (2:ℝ)^d ≤ ∑ b ∈ T,(2:ℝ)^(d-e b) := by exact_mod_cast H
  have heq (b) (hb : b ∈ T) : (2:ℝ)^(d-e b)=((2:ℝ)^e b)⁻¹*2^d := by
    have h := pow_sub_mul_pow (2:ℝ) (hlen b (hpT b hb))
    field_simp
    linarith
  rw [Finset.sum_congr rfl heq,← Finset.sum_mul] at Hr
  have HH := mul_lt_mul_of_pos_right (hcost T hpT) (by positivity : 0 < (2:ℝ)^d)
  linarith

/-- Well-founded, potentially infinite two-endpoint Kraft allocation. At each bit position
`t` every finite subfamily of reservations through `t` has Kraft load ≤η. The resulting
words use their first d bits as labels: on any intersecting pair, the shorter prefix cannot
match. All quantifiers include infinite predecessor sets, without any enumeration assumption. -/
theorem interval_prefix_allocation {ι : Type*} (r : ι → ι → Prop) (hwf : WellFounded r)
    (d p n : ι → ℕ) (hd : ∀ b a, r b a → d b ≤ d a)
    (hit : ∀ b a, r b a → (∃ t, t ∈ Finset.Ico (p b) (n b) ∧ t ∈ Finset.Ico (p a) (n a)) →
      p a ∈ Finset.Ico (p b) (n b) ∨ n a-1 ∈ Finset.Ico (p b) (n b))
    {η : ℝ} (hη : η<1/2)
    (hload : ∀ (t : ℕ) (T : Finset ι), (∀ b ∈ T,t ∈ Finset.Ico (p b) (n b)) →
      ∑ b ∈ T,((2:ℝ)^(d b))⁻¹ ≤ η) :
    ∃ w : (a : ι) → Fin (2^d a), ∀ b a, r b a →
      (∃ t,t ∈ Finset.Ico (p b) (n b) ∧ t ∈ Finset.Ico (p a) (n a)) →
      (w a).val % 2^d b ≠ (w b).val := by
  classical
  let meets (b a : ι) := ∃ t,t ∈ Finset.Ico (p b) (n b) ∧ t ∈ Finset.Ico (p a) (n a)
  have step (a : ι) (prev : (b : ι) → r b a → Fin (2^d b)) :
      ∃ w : Fin (2^d a), ∀ b (hba : r b a), meets b a → w.val % 2^d b ≠ (prev b hba).val := by
    let v := fun b => if h : r b a then (prev b h).val else 0
    obtain ⟨w,hw⟩ := find_prefix (d a) d v (fun b => r b a ∧ meets b a)
      (fun b h => hd b a h.1) (by
        intro T hT
        let L := T.filter fun b => p a ∈ Finset.Ico (p b) (n b)
        have hL := hload (p a) L (fun b hb => (Finset.mem_filter.mp hb).2)
        have hR := hload (n a-1) (T \ L) (by
          intro b hb
          obtain ⟨hb',hne⟩ := Finset.mem_sdiff.mp hb
          obtain ⟨hr,hm⟩ := hT b hb'
          exact (hit b a hr hm).resolve_left (fun h => hne (Finset.mem_filter.mpr ⟨hb',h⟩)))
        have he := Finset.sum_sdiff (f := fun b => ((2:ℝ)^(d b))⁻¹) (show L ⊆ T from Finset.filter_subset _ _)
        linarith)
    refine ⟨w,?_⟩
    intro b hba hm
    simpa [v,hba] using hw b ⟨hba,hm⟩
  let F := fun a prev => (step a prev).choose
  let w := hwf.fix F
  refine ⟨w,?_⟩
  intro b a hba hmeet
  have hua : w a = F a (fun y _ => w y) := hwf.fix_eq F a
  rw [hua]
  exact (step a (fun y _ => w y)).choose_spec b hba hmeet

end UniqueSums
