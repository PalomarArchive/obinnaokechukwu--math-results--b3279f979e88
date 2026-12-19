module

public import UniqueSums.CornerCounts
public import UniqueSums.PrescribedWord

@[expose] public section

/-! # All subsets of a prescribed set of binary digit positions
Finite selections are counted by a genuine powerset injection into the initial interval. -/
namespace UniqueSums.Extremal
open scoped Classical

def supported (S : Set ℕ) : Set ℕ := {a | ∀ k,a.testBit k=true → k∈S}

theorem support_unique (S : Set ℕ) : PairUnique (supported S) (supported Sᶜ) := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩ ⟨c,d⟩ ⟨hc,hd⟩ he
  change a+b=c+d at he
  by_cases H : a=c
  · have hh : b=d := by omega
    exact Prod.ext H hh
  have H' : d≠b := by omega
  have dif : ((a:ℤ)-c)=((d:ℤ)-b) := by omega
  have hsupp (T : Set ℕ) (x y : ℕ) (hx : x∈supported T) (hy : y∈supported T) (hne : x≠y) :
      padicValInt 2 ((x:ℤ)-y)∈T := by
    let k:=padicValInt 2 ((x:ℤ)-y)
    have hv := (first_differing_bit hne).2
    by_contra hk
    have h1 : x.testBit k=false := Bool.eq_false_iff.mpr (fun h=>hk (hx _ h))
    have h2 : y.testBit k=false := Bool.eq_false_iff.mpr (fun h=>hk (hy _ h))
    exact hv (h1.trans h2.symm)
  have h1:=hsupp S a c ha hc H
  have h2:=hsupp Sᶜ d b hd hb H'
  exact False.elim (h2 (dif ▸ h1))

noncomputable def positions (S : Set ℕ) (n : ℕ) := (Finset.range n).filter (·∈S)

theorem choose_allowed (S : Set ℕ) (W : Finset ℕ) (N : ℕ) (hs : ∀ j∈W,j∈S)
    (bound : ∑ j∈W,2^j ≤ N) : 2^W.card≤(initial (supported S) N).card := by
  classical
  rw [←Finset.card_powerset]
  apply Finset.card_le_card_of_injOn Finset.equivBitIndices.symm _ Finset.equivBitIndices.symm.injective.injOn
  intro t ht; have hsub := Finset.mem_powerset.mp ht
  apply mem_prefix.mpr; constructor
  · change (∑ j∈t,2^j)≤N
    exact (Finset.sum_le_sum_of_subset hsub).trans bound
  · intro j hj
    apply hs j; apply hsub
    have he:=Finset.equivBitIndices.apply_symm_apply t
    have H : j∈Finset.equivBitIndices (Finset.equivBitIndices.symm t) := by
      simpa only [Finset.equivBitIndices_apply,List.mem_toFinset,Nat.mem_bitIndices] using hj
    rwa [he] at H

theorem low_word_bound (W : Finset ℕ) (n : ℕ) (h : ∀ j∈W,j<n) : ∑ j∈W,2^j<2^n := by
  apply nat_lt_two_pow_of_high_zero; intro j hj
  have H : (∑ l∈W,2^l : ℕ).bitIndices.toFinset=W := Finset.toFinset_bitIndices_sum_two_pow W
  apply Bool.eq_false_iff.mpr; intro hh
  have hmem : j∈(∑ l∈W,2^l:ℕ).bitIndices.toFinset := by simpa only [List.mem_toFinset,Nat.mem_bitIndices] using hh
  rw [H] at hmem; exact (h j hmem).not_ge hj

theorem dyadic_support (S : Set ℕ) (n : ℕ) {N : ℕ} (hn : 2^n≤N) :
    2^(positions S n).card≤(initial (supported S) N).card :=
  choose_allowed S (positions S n) N (fun _ hj=>(Finset.mem_filter.mp hj).2)
    ((low_word_bound _ n (fun _ hj=>Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).le.trans hn)

theorem extra_support (S : Set ℕ) (n t : ℕ) (hn : n∈S) (h : ∀ j∈positions S n,j<t) :
    2^(1+(positions S n).card) ≤ (initial (supported S) (2^n+2^t)).card := by
  classical
  have hnot : n∉positions S n := by simp [positions]
  have H := choose_allowed S (insert n (positions S n)) (2^n+2^t)
    (fun j hj => by
      rcases Finset.mem_insert.mp hj with rfl|ha
      · exact hn
      · exact (Finset.mem_filter.mp ha).2) (by
      rw [Finset.sum_insert hnot]; exact Nat.add_le_add_left (low_word_bound _ _ h).le _)
  simpa [Finset.card_insert_of_notMem hnot,Nat.add_comm] using H

end UniqueSums.Extremal
