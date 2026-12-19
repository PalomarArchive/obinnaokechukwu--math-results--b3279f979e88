module

public import Shellsort.Network

@[expose] public section

/-! # Sorting one chain family preserves the other orders (Lemma 6)
The direct counting proof avoids artificial padding values: after an order
violation, each position of a terminal portion of a chain can be injected into
the same set minus its first element. The integer stamp also handles positions
translated beyond the right boundary.
-/

open Finset
namespace Shellsort
variable {n h k : ℕ} {α : Type*} [LinearOrder α]

theorem GapOrdered.related {A : Fin n → α} (ha : GapOrdered h A) {i j : Fin n}
    (hle : i≤j) (hm : i.val ≡ j.val [MOD h]) : A i ≤ A j := by
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' (show i.val≤j.val from hle)).1 hm
  have he : i.val+d*h = j.val := by rw [Nat.mul_comm]; have := (show i.val≤j.val from hle); omega
  have hh := ha.steps i d (he ▸ j.isLt)
  convert hh using 2; exact Fin.ext he.symm

/-- B is a reordering of A by permutations within individual h-chains. -/
def ChainReorders (h : ℕ) (A B : Fin n → α) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), (∀ i, (σ i).val ≡ i.val [MOD h]) ∧ ∀ i, B i = A (σ i)

omit [LinearOrder α] in
theorem ChainReorders.refl (h : ℕ) (A : Fin n → α) : ChainReorders h A A :=
  ⟨Equiv.refl _,fun _ => Nat.ModEq.refl _,fun _ => rfl⟩

omit [LinearOrder α] in
theorem ChainReorders.trans {A B C : Fin n → α} (h₁ : ChainReorders h A B)
    (h₂ : ChainReorders h B C) : ChainReorders h A C := by
  obtain ⟨σ,hs,he⟩ := h₁
  obtain ⟨τ,ht,hf⟩ := h₂
  exact ⟨τ.trans σ,fun i => (hs _).trans (ht i),fun i => (hf i).trans (he _)⟩

theorem Gate.chainReorders (e : Gate n h) (A : Fin n → α) : ChainReorders h A (e.run A) := by
  by_cases hb : A e.hi < A e.lo
  · refine ⟨Equiv.swap e.lo e.hi,?_,?_⟩
    · intro z
      have base : e.lo.val ≡ e.hi.val [MOD h] := by rw [e.step]; change e.lo.val % h=(e.lo.val+h)%h; simp
      by_cases h₁ : z=e.lo; · subst z; simpa using base.symm
      by_cases h₂ : z=e.hi; · subst z; simpa using base
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · simp [Gate.run,hb,Gate.exchanged]
  · simpa [Gate.run,hb] using ChainReorders.refl h A

theorem Pass.chainReorders (p : Pass n) (A : Fin n → α) : ChainReorders p.gap A (p.eval A) := by
  have aux (es : List (Gate n p.gap)) (B : Fin n → α) : ChainReorders p.gap B (Pass.evalGates es B) := by
    induction es generalizing B with
    | nil => exact ChainReorders.refl _ _
    | cons e es ih => exact (e.chainReorders B).trans (ih _)
  exact aux _ _

/-- Any complete sort of the h-chains, regardless of the implementation,
preserves every previous k-order. No assumed rank or padding compatibility. -/
theorem preserves_gap_order {A B : Fin n → α} (hperm : ChainReorders h A B)
    (hh : GapOrdered h B) (hk : GapOrdered k A) : GapOrdered k B := by
  classical
  obtain ⟨σ,hσ,hv⟩ := hperm
  intro i j he
  by_contra! hbad
  let S := univ.filter fun p : Fin n => i ≤ p ∧ p.val ≡ i.val [MOD h]
  have hi : i ∈ S := mem_filter.2 ⟨mem_univ _,le_rfl,Nat.ModEq.refl _⟩
  let stamp (r : Fin n) := if hr : r.val+k<n then (σ ⟨r.val+k,hr⟩).val else r.val+k
  have grow (p : Fin n) (hp : p ∈ S) : ∃ r ∈ S.erase i, stamp r = (σ p).val+k := by
    obtain ⟨hip, hm⟩ := (mem_filter.1 hp).2
    have hmσ : (σ p).val ≡ i.val [MOD h] := (hσ p).trans hm
    by_cases hq : (σ p).val+k<n
    · let q : Fin n := ⟨(σ p).val+k,hq⟩
      let t := σ.symm q
      have ht : σ t = q := σ.apply_symm_apply q
      have hmt : t.val ≡ j.val [MOD h] := by
        have H := (hσ t).symm
        rw [ht] at H
        exact H.trans (he ▸ hmσ.add_right k)
      have hlt : j < t := by
        by_contra! hle
        have Ht := hh.related hle hmt
        have Hs := hh.related (show i≤p from hip) hm.symm
        have Ha := hk (σ p) q rfl
        rw [hv p] at Hs
        rw [hv t,ht] at Ht
        exact (not_lt_of_ge (Hs.trans (Ha.trans Ht))) hbad
      have hlt' : j.val < t.val := hlt
      let r : Fin n := ⟨t.val-k,by have := t.isLt; omega⟩
      have hr : r.val+k=t.val := by change t.val-k+k=t.val; omega
      have him : i < r := by change i.val < t.val-k; omega
      have hm' : r.val ≡ i.val [MOD h] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl k) (by rwa [hr,←he])
      refine ⟨r, mem_erase.2 ⟨him.ne',mem_filter.2 ⟨mem_univ _,him.le,hm'⟩⟩,?_⟩
      have hrn : r.val+k<n := hr ▸ t.isLt
      have ht' : (⟨r.val+k,hrn⟩ : Fin n)=t := Fin.ext hr
      simp [stamp,hrn,ht',ht,q]
    · let r := σ p
      have him : i < r := by change i.val < (σ p).val; have := j.isLt; omega
      exact ⟨r,mem_erase.2 ⟨him.ne',mem_filter.2 ⟨mem_univ _,him.le,hmσ⟩⟩,by simp [stamp,r,hq]⟩
  choose f hf hfun using grow
  let F (x : S) : S.erase i := ⟨f x x.property,hf x x.property⟩
  have inj : Function.Injective F := by
    intro a b heq
    apply Subtype.ext
    apply σ.injective
    apply Fin.ext
    have eq₁ : f _ a.property = f _ b.property := congrArg Subtype.val heq
    have eq₂ := congrArg stamp eq₁
    rw [hfun _ a.property,hfun _ b.property] at eq₂; omega
  have hc := Fintype.card_le_of_injective F inj
  simp only [Fintype.card_coe] at hc
  have hc' := card_erase_add_one hi; omega

end Shellsort
