module
public import Patience.EqualizerVotingUpper
public import Patience.EqualizerVotingTour
/-! # The genuine maximum voting weight at a specified number of voters -/
open scoped BigOperators
namespace Patience.Voting

/-- Independent of names chosen for voters. Zero represents an empty class. -/
@[expose] public def totals (n : ℕ) : Set ℕ := {a | a=0 ∨
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℤ), Fintype.card ι=n ∧ Certified w ∧ (∑ i,w i)=(a:ℤ)}
@[expose] public noncomputable def W (n : ℕ) : ℕ := sSup (totals n)

public theorem total_le {n a : ℕ} (ha : a∈totals n) :
    (a:ℝ) ≤ Upper.heightBound 1 n := by
  rcases ha with rfl|⟨ι,inst,w,hcard,hw,hs⟩
  · norm_num only [Nat.cast_zero]; unfold Upper.heightBound; positivity
  · by_cases hn : Nonempty ι
    · have hh := certified_total_le hw
      rw [hcard,hs] at hh; exact_mod_cast hh
    · have : IsEmpty ι := not_nonempty_iff.mp hn
      simp only [Finset.univ_eq_empty,Finset.sum_empty] at hs
      have : a=0 := by omega
      rw [this]; norm_num only [Nat.cast_zero]; unfold Upper.heightBound; positivity

public theorem totals_bdd (n : ℕ) : BddAbove (totals n) := by
  exact ⟨⌈Upper.heightBound 1 n⌉₊,fun a ha => by
    exact_mod_cast (total_le ha).trans (Nat.le_ceil _)⟩

public theorem W_mem (n : ℕ) : W n ∈ totals n :=
  Nat.sSup_mem (show (totals n).Nonempty from ⟨0,Or.inl rfl⟩) (totals_bdd n)

public theorem W_upper (n : ℕ) : (W n:ℝ) ≤ Upper.heightBound 1 n := total_le (W_mem n)

public theorem certified_le_W {ι : Type} [Fintype ι] {w : ι → ℤ} {n : ℕ}
    (hc : Fintype.card ι=n) (hw : Certified w) : ((∑ i,w i:ℤ):ℝ) ≤ (W n:ℝ) := by
  have h0 : 0≤∑ i,w i := Finset.sum_nonneg (fun i _ => hw.majority.1 i)
  have he := Int.toNat_of_nonneg h0
  have hm : (∑ i,w i).toNat ∈ totals n := Or.inr ⟨ι,inferInstance,w,hc,hw,he.symm⟩
  have hh : (∑ i,w i).toNat≤W n := le_csSup (totals_bdd n) hm
  exact_mod_cast (he ▸ (show (((∑ i,w i).toNat:ℕ):ℤ) ≤ (W n:ℤ) by exact_mod_cast hh) :
    (∑ i,w i) ≤ (W n:ℤ))

/-- For self-dual quota rules, unique minimum weights with arbitrary quota
are exactly the class counted by W, not an assumed strict-majority subclass. -/
public theorem certified_of_minimizing {ι : Type*} [Fintype ι] {R : (ι → Bool) → Prop}
    {w : ι → ℤ} {Q : ℝ} (hw : quotaRep R w Q)
    (hd : ∀ u, R u ↔ ¬R (fun i => !(u i))) (hp : ∀ j, pivotal R j)
    (hm : ∀ z q, quotaRep R z q →
      (∑ i,w i) ≤ ∑ i,z i ∧ ((∑ i,z i)=(∑ i,w i) → z=w)) : Certified w := by
  have hs := strict_majority hw hd
  have he : wins w=R := by
    funext u; apply propext; by_cases hu : R u
    · exact iff_of_true (by change 0<2*yesWeight w u-(∑ i,w i); have := (hs u).1 hu; omega) hu
    · exact iff_of_false (by change ¬0<2*yesWeight w u-(∑ i,w i); have := (hs u).2 hu; omega) hu
  refine ⟨monotone_wins w hw.1,he ▸ hd,he ▸ hp,?_,he ▸ hm⟩
  rw [he]; refine ⟨hw.1,fun u => ?_⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  constructor
  · intro hu; exact_mod_cast (by have := (hs u).1 hu; omega : (∑ i,w i) ≤ yesWeight w u *2)
  · intro hu; by_contra hn; have h' := (hs u).2 hn
    have : (∑ i,w i) ≤ yesWeight w u*2 := by exact_mod_cast hu
    omega
end Patience.Voting
