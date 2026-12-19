module

public import UniqueSums.Dyadic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Sigma

@[expose] public section

/-! # Counting signed tuple differences in one common length window
Finite combinatorial core of Lemma 3.1. Every shell is counted together.
The boxes need not be products or follow a density hypothesis for this step. -/

namespace UniqueSums
open scoped BigOperators Classical

/-- Tuples outside the distinguished coordinate are encoded by filling it with zero. -/
def othersSum {r : ℕ} (i : Fin r) (v : Fin r → ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.erase i, v j

/-- The integers of A sharing the designated cell of width 2^h with b. -/
noncomputable def aligned (A : Set ℕ) (h b : ℕ) : Finset ℕ :=
  (Finset.Ico ((b/2^h)*2^h) ((b/2^h+1)*2^h)).filter (· ∈ A)

theorem aligned_bounds {A : Set ℕ} {h b a : ℕ} (ha : a ∈ aligned A h b) :
    a ∈ A ∧ -(2:ℤ)^h < (a:ℤ)-b ∧ (a:ℤ)-b < 2^h := by
  obtain ⟨hl,hA⟩ := Finset.mem_filter.mp ha
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hl
  have h3 := Nat.mul_div_le b (2^h)
  have h4 := Nat.lt_mul_div_succ b (show 0 < 2^h by positivity)
  rw [Nat.mul_comm] at h3 h4
  rw [Nat.add_mul,Nat.one_mul] at h2 h4
  have h5 : (2:ℤ)^h = ((2^h:ℕ):ℤ) := by push_cast; rfl
  rw [h5]
  exact ⟨hA,by omega,by omega⟩

private theorem signed_restore {r : ℕ} {A : Fin r → Set ℕ} (hu : UniqueSumsFamily A)
    (i : Fin r) {v w : Fin r → ℕ} {a b : ℕ} (ha : a ∈ A i) (hb : b ∈ A i)
    (hvi : v i=0) (hwi : w i=0) (hv : ∀ j ≠ i, v j ∈ A j) (hw : ∀ j ≠ i, w j ∈ A j)
    (he : (a:ℤ) - othersSum i v = (b:ℤ) - othersSum i w) : v=w ∧ a=b := by
  let x (j : Fin r) : A j := ⟨Function.update v i a j, by
    by_cases hj : j=i
    · subst j; simpa using ha
    · simpa [Function.update_of_ne hj] using hv j hj⟩
  let y (j : Fin r) : A j := ⟨Function.update w i b j, by
    by_cases hj : j=i
    · subst j; simpa using hb
    · simpa [Function.update_of_ne hj] using hw j hj⟩
  have hs (v : Fin r → ℕ) (a : ℕ) : ∑ j ∈ Finset.univ.erase i, ((Function.update v i a j : ℕ):ℤ) =
        (othersSum i v : ℤ) := by
    unfold othersSum; push_cast
    apply Finset.sum_congr rfl
    intro j hj; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hxy : x = y := by
    apply signed_tuple_injective hu i
    change (Function.update v i a i : ℤ) - _ = (Function.update w i b i : ℤ) - _
    simpa only [x,y,Function.update_self,hs] using he
  have h coord := congrArg Subtype.val (congrFun hxy coord)
  constructor
  · funext j
    by_cases hj : j=i
    · subst j; exact hvi.trans hwi.symm
    · simpa [x,y,Function.update_of_ne hj] using h j
  · simpa [x,y] using h i

/-- Two distinct positive dyadic shells are disjoint. -/
theorem shell_label_unique {n m b : ℕ} (hn : 0<n) (hm : 0<m)
    (hnl : 2^(n-1) ≤ b) (hnh : b < 2^n) (hml : 2^(m-1) ≤ b) (hmh : b < 2^m) : n=m := by
  rcases lt_trichotomy n m with h|h|h
  · have hh : (2:ℕ)^n ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · exact h
  · have hh : (2:ℕ)^m ≤ 2^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- All length-2^h collisions across different scales compete for fewer than 2^(h+1)
integer signed sums; the shell label n is recovered from the other coordinates. -/
theorem all_shell_window {r : ℕ} {A : Fin r → Set ℕ} (hu : UniqueSumsFamily A) (i : Fin r)
    (h : ℕ) (N : Finset ℕ) (box : ℕ → Finset (Fin r → ℕ))
    (hn : ∀ n ∈ N, 0<n)
    (hb : ∀ n ∈ N, ∀ v ∈ box n, v i=0 ∧ (∀ j ≠ i, v j ∈ A j) ∧
       2^(n-1) ≤ othersSum i v ∧ othersSum i v < 2^n) :
    (∑ n ∈ N, ∑ v ∈ box n, (aligned (A i) h (othersSum i v)).card) < 2^(h+1) := by
  let entries := N.sigma fun n => (box n).sigma fun v => aligned (A i) h (othersSum i v)
  let score := fun z : (n : ℕ) × ((v : Fin r → ℕ) × ℕ) =>
    (z.2.2:ℤ) - (othersSum i z.2.1:ℤ)
  have hcount : entries.card ≤ (Finset.Ioo (-(2:ℤ)^h) ((2:ℤ)^h)).card := by
    apply Finset.card_le_card_of_injOn score
    · rintro ⟨n,v,a⟩ he
      exact Finset.mem_Ioo.mpr (aligned_bounds (Finset.mem_sigma.mp (Finset.mem_sigma.mp he).2).2).2
    · rintro ⟨n,v,a⟩ hnva ⟨m,w,b⟩ hmwb he
      obtain ⟨hn',hv'⟩ := Finset.mem_sigma.mp hnva
      obtain ⟨hm',hw'⟩ := Finset.mem_sigma.mp hmwb
      obtain ⟨hv,ha⟩ := Finset.mem_sigma.mp hv'
      obtain ⟨hw,hb'⟩ := Finset.mem_sigma.mp hw'
      obtain ⟨hvi,hvj,hvl,hvh⟩ := hb n hn' v hv
      obtain ⟨hwi,hwj,hwl,hwh⟩ := hb m hm' w hw
      obtain ⟨rfl,rfl⟩ := signed_restore hu i (aligned_bounds ha).1 (aligned_bounds hb').1
         hvi hwi hvj hwj he
      have H := shell_label_unique (hn n hn') (hn m hm') hvl hvh hwl hwh
      subst m; rfl
  have hsc : entries.card = ∑ n ∈ N, ∑ v ∈ box n, (aligned (A i) h (othersSum i v)).card := by
    simp [entries, Finset.card_sigma]
  have hp : 0 < (2:ℤ)^h := by positivity
  have hlen := Int.card_Ioo_of_lt (-(2:ℤ)^h) ((2:ℤ)^h) (neg_lt_self hp)
  have hsize : (Finset.Ioo (-(2:ℤ)^h) ((2:ℤ)^h)).card < (2:ℕ)^(h+1) := by
    zify
    rw [hlen,pow_succ]
    omega
  rw [← hsc]
  exact hcount.trans_lt hsize

end UniqueSums
