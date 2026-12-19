module

public import Shellsort.Network

@[expose] public section

/-! # The operational lower bounds for complete passes
Nonmonotone and repeated gaps are allowed. Two independent reversed examples
force a small gap and a linear amount of work even when n/b is close to two.
-/

open Finset Real
namespace Shellsort.Network
variable {n : ℕ}

/-- Exchange the keys at 0 and b. Every gap bigger than b sees only correctly
ordered pairs, but this distinct-key permutation is not b-ordered. -/
theorem exists_small_gap_perm (P : List (Pass n)) {b : ℕ} (hb : 0<b) (hn : b<n)
    (hs : OrdersPerm P b) : ∃ g ∈ gaps P, g ≤ b := by
  by_contra! hlarge
  let z : Fin n := ⟨0,by omega⟩
  let k : Fin n := ⟨b,hn⟩
  let A := Equiv.swap z k
  have hz : z ≠ k := by intro H; have := congrArg Fin.val H; change 0=b at this; omega
  have hprev (p : Pass n) (hp : p∈P) : GapOrdered p.gap A := by
    intro i j he
    have hh : b<p.gap := hlarge _ (List.mem_map_of_mem hp)
    have h₁ : j ≠ z := by intro H; subst j; change 0=_ at he; omega
    have h₂ : j ≠ k := by intro H; subst j; change b=_ at he; omega
    change Equiv.swap z k i ≤ Equiv.swap z k j
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    by_cases hi : i=z
    · subst i; rw [Equiv.swap_apply_left]; change b≤j.val; omega
    by_cases hi' : i=k
    · subst i; rw [Equiv.swap_apply_right]; exact Nat.zero_le _
    rw [Equiv.swap_apply_of_ne_of_ne hi hi']; change i.val≤j.val; omega
  have horder := hs A; rw [run_of_ordered P hprev] at horder
  have H := horder z k (by simp [z,k])
  change Equiv.swap z k z ≤ Equiv.swap z k k at H
  rw [Equiv.swap_apply_left,Equiv.swap_apply_right] at H
  change b≤0 at H; omega

theorem exists_small_gap (P : List (Pass n)) {b : ℕ} (hb : 0<b) (hn : b<n)
    (hs : Orders P b (Fin n)) : ∃ g ∈ gaps P, g ≤ b := exists_small_gap_perm P hb hn (fun A => hs A)

private theorem run_static (P : List (Pass n)) {α : Type*} [LinearOrder α] (i : Fin n)
    (ha : ∀ p ∈ P, ∀ e ∈ p.gates, i≠e.lo ∧ i≠e.hi) (A : Fin n → α) : run P A i=A i := by
  have g {h : ℕ} (es : List (Gate n h)) (he : ∀ e ∈ es, i≠e.lo ∧ i≠e.hi) (B : Fin n → α) :
      Pass.evalGates es B i = B i := by
    induction es generalizing B with
    | nil => rfl
    | cons e es ih =>
      rw [Pass.evalGates,ih (fun ee hee => he ee (List.mem_cons_of_mem _ hee))]
      obtain ⟨hl,hr⟩ := he e List.mem_cons_self
      by_cases hi : B e.hi < B e.lo
      · simp [Gate.run,hi,Gate.exchanged,Equiv.swap_apply_of_ne_of_ne hl hr]
      · simp [Gate.run,hi]
  induction P generalizing A with
  | nil => rfl
  | cons p ps ih =>
    rw [run,ih (fun pp hh => ha pp (List.mem_cons_of_mem _ hh))]
    exact g p.gates (ha p List.mem_cons_self) A

private def marks {h : ℕ} (b : ℕ) (e : Gate n h) : Finset ℕ :=
  {e.lo.val,e.hi.val,e.lo.val-b,e.hi.val-b}

private theorem marks_le {h : ℕ} (b : ℕ) (e : Gate n h) : (marks b e).card ≤ 4 := by
  unfold marks
  grw [card_insert_le,card_insert_le,card_insert_le]; simp

private noncomputable def footprints (P : List (Pass n)) (b : ℕ) : Finset ℕ := by
  classical
  exact univ.biUnion fun j : Fin (gaps P).length =>
    univ.biUnion fun k : Fin (passAt P j).gates.length => marks b ((passAt P j).gates.get k)

private theorem mark_in (P : List (Pass n)) (b : ℕ) {p : Pass n} (hp : p∈P)
    {e : Gate n p.gap} (he : e∈p.gates) {x : ℕ} (hx : x∈marks b e) : x∈footprints P b := by
  classical
  obtain ⟨j,hj⟩ := List.mem_iff_get.1 hp
  let j' : Fin (gaps P).length := ⟨j.val,by simp⟩
  have H : passAt P j' = p := hj
  subst p
  obtain ⟨k,rfl⟩ := List.mem_iff_get.1 he
  exact mem_biUnion.2 ⟨j',mem_univ _,mem_biUnion.2 ⟨k,mem_univ _,hx⟩⟩

theorem linear_touch_bound_perm (P : List (Pass n)) {b : ℕ} (hb : 0<b) (hs : OrdersPerm P b) :
    n-b ≤ 4*size P := by
  classical
  have hf : range (n-b) ⊆ footprints P b := by
    intro x hx; have hxn := mem_range.1 hx
    by_contra hh
    let i : Fin n := ⟨x,by omega⟩
    let j : Fin n := ⟨x+b,by omega⟩
    have he (p : Pass n) (hp : p∈P) (e : Gate n p.gap) (he : e∈p.gates) :
        i≠e.lo ∧ i≠e.hi ∧ j≠e.lo ∧ j≠e.hi := by
      have H := fun h => hh (mark_in P b hp he h)
      have HL : x ≠ e.lo.val := fun h => H (by simp [marks,h])
      have HR : x ≠ e.hi.val := fun h => H (by simp [marks,h])
      have HL' : x ≠ e.lo.val-b := fun h => H (by simp [marks,h])
      have HR' : x ≠ e.hi.val-b := fun h => H (by simp [marks,h])
      exact ⟨fun h => HL (congrArg Fin.val h),fun h => HR (congrArg Fin.val h),
        fun h => HL' (by have H' : x+b=e.lo.val := congrArg Fin.val h; omega),
        fun h => HR' (by have H' : x+b=e.hi.val := congrArg Fin.val h; omega)⟩
    let A := (Fin.revPerm : Equiv.Perm (Fin n))
    have H := hs A i j rfl
    rw [run_static P i (fun p hp e hp' => ⟨(he p hp e hp').1,(he p hp e hp').2.1⟩),
        run_static P j (fun p hp e hp' => (he p hp e hp').2.2)] at H
    have hgt : A j < A i := Fin.rev_lt_rev.2 (show i < j by change x<x+b; omega)
    exact hgt.not_ge H
  have H := Finset.card_le_card hf
  rw [card_range] at H
  apply H.trans
  unfold footprints
  apply card_biUnion_le.trans
  unfold size; rw [mul_sum]; apply sum_le_sum; intro j _
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : Fin (passAt P j).gates.length, 4 := sum_le_sum fun k _ => marks_le b _
    _ = _ := by simp [Pass.size,Nat.mul_comm]


theorem linear_touch_bound (P : List (Pass n)) {b : ℕ} (hb : 0<b) (hs : Orders P b (Fin n)) :
    n-b ≤ 4*size P := linear_touch_bound_perm P hb (fun A => hs A)

/-- The size and depth halves of Theorem 1 with absolute explicit constants.
Adding the linear touch bound to the packing estimate avoids a ratio split. -/
theorem optimal_lower_perm (P : List (Pass n)) {b : ℕ} (hb : 0<b) (hbn : 2*b≤n)
    (hc : CompletePerm P) (hs : OrdersPerm P b) :
    (n:ℝ)*(log ((n:ℝ)/b))^2 ≤ 264*size P ∧ (log ((n:ℝ)/b))^2 ≤ 132*depth P := by
  obtain ⟨g,hg,hgb⟩ := exists_small_gap_perm P hb (by omega) hs
  have hh := inversion_bound (gaps P) (fun x hx => (valid_gaps P x hx).1) hg (show 2*g ≤ n by omega)
  have hgp : 0 < (g:ℝ) := by exact_mod_cast (valid_gaps P g hg).1
  have hbp : 0 < (b:ℝ) := by exact_mod_cast hb
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hratio : 1 ≤ (n:ℝ)/b := (le_div_iff₀ hbp).2 (by simp; exact_mod_cast (show b≤n by omega))
  have hgr : (g:ℝ) ≤ b := by exact_mod_cast hgb
  have hlr := Real.log_le_log (div_pos hnp hbp) (div_le_div_of_nonneg_left hnp.le hgp hgr)
  have hlog := pow_le_pow_left₀ (Real.log_nonneg hratio) hlr 2
  obtain ⟨hsize,hd,_⟩ := resources_perm P hc
  have hsize' : (∑ j, (charge n (gaps P) j:ℝ)) ≤ size P := by exact_mod_cast hsize
  have hcap := hh.1.trans (hh.2.trans (mul_le_mul_of_nonneg_left hsize' (by positivity)))
  have hcap' : ((log ((n:ℝ)/g))^2-(log 2)^2)*n ≤ 256*size P := by
    apply (le_div_iff₀ hnp).1; simpa [div_mul_eq_mul_div] using hcap
  have ht := linear_touch_bound_perm P hb hs
  have he : n ≤ 8*size P := by omega
  have he' : (n:ℝ)≤8*size P := by exact_mod_cast he
  have h₂lo : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h₂hi : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₂ : (log 2)^2 ≤ 1 := by nlinarith [mul_nonneg h₂lo (sub_nonneg.2 h₂hi)]
  have hmain : (n:ℝ)*(log ((n:ℝ)/b))^2 ≤ 264*size P := by
    nlinarith only [hcap',he',mul_le_mul_of_nonneg_left h₂ hnp.le, mul_le_mul_of_nonneg_left hlog hnp.le]
  have hd' : 2*(size P:ℝ) ≤ (n:ℝ)*depth P := by exact_mod_cast hd
  refine ⟨hmain,(mul_le_mul_iff_right₀ hnp).1 ?_⟩
  linarith only [hmain,hd']

theorem optimal_lower (P : List (Pass n)) {b : ℕ} (hb : 0<b) (hbn : 2*b≤n)
    (hc : CompleteOn P (Fin n)) (hs : Orders P b (Fin n)) :
    (n:ℝ)*(log ((n:ℝ)/b))^2 ≤ 264*size P ∧ (log ((n:ℝ)/b))^2 ≤ 132*depth P :=
  optimal_lower_perm P hb hbn (fun A => hc A) (fun A => hs A)

/-- The actual sorting-network family conclusion of Corollary 7, not an
assumption that g=1 or that the network size covers the independent witnesses. -/
theorem sorting_distinct_gaps {n : ℕ} (hn : 2≤n) (P : List (Pass n))
    (hc : CompleteOn P (Fin n)) (hs : Orders P 1 (Fin n)) {C : ℝ} (hC : 0≤C)
    (hu : (size P:ℝ) ≤ C*n*(log n)^2) :
    (log n)^2 ≤ (6*(exp 1+256*C+1))^2*((gaps P).toFinset.card:ℝ) := by
  obtain ⟨g,hg,h1⟩ := exists_small_gap P (by decide : 0<1) (by omega) hs
  have hgp := (valid_gaps P g hg).1
  have : g = 1 := by omega
  subst g
  apply distinct_gap_growth hn (gaps P) hg (valid_gaps P) hC _ hu
  exact_mod_cast (resources P hc).1

end Shellsort.Network
