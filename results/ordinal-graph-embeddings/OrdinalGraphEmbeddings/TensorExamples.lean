module
public import OrdinalGraphEmbeddings.FractionalCovering
public import OrdinalGraphEmbeddings.TensorCovering
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import all OrdinalGraphEmbeddings.FiniteCuts

/-! # Explicit uniform cut and transversal examples
The examples in the last paragraphs of Sections 5 and 6. -/
@[expose] public section
open scoped BigOperators
namespace OrdinalGraphEmbeddings
namespace TensorExamples

/-- Every k-subset of [N]. -/
def uniformFamily (N k : ℕ) : Finset (Finset (Fin N)) :=
  Finset.univ.powersetCard k

@[simp] theorem mem_uniformFamily {N k : ℕ} {S : Finset (Fin N)} :
    S∈uniformFamily N k ↔ S.card=k := by simp [uniformFamily]

theorem uniform_nonempty {N k : ℕ} (hk : k≤N) : (uniformFamily N k).Nonempty := by
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin N))) (by simp; omega)
  exact ⟨S,mem_uniformFamily.mpr hs⟩

theorem uniform_member_nonempty {N k : ℕ} (hk : 0<k) :
    ∀ S∈uniformFamily N k,S.Nonempty := by
  intro S hs
  exact Finset.card_pos.mp ((mem_uniformFamily.mp hs).symm ▸ hk)

/-- A support hits all k-subsets iff it has at least N−k+1 points. -/
theorem uniform_support_iff {N k : ℕ} (hk : 0<k) (hN : k≤N) (T : Finset (Fin N)) :
    (∀ S∈uniformFamily N k, ∃ i∈S,i∈T) ↔ N-k+1≤T.card := by
  classical
  constructor
  · intro H
    by_contra! h
    have hc : k≤Tᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
    obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq hc
    obtain ⟨i,hi,hit⟩ := H S (mem_uniformFamily.mpr hcard)
    exact Finset.mem_compl.mp (hS hi) hit
  · intro h S hs
    by_contra! H
    have hSc : S⊆Tᶜ := fun i hi ↦ Finset.mem_compl.mpr (H i hi)
    have hle := Finset.card_le_card hSc
    rw [mem_uniformFamily.mp hs,Finset.card_compl,Fintype.card_fin] at hle
    omega

theorem uniform_tau_one {N k : ℕ} (hk : 0<k) (hN : k≤N) :
    tau_b (uniformFamily N k) 1=N-k+1 := by
  classical
  obtain ⟨m,hm,ht⟩ := tau_b_attained (uniformFamily N k) 1 (uniform_member_nonempty hk)
  let T : Finset (Fin N) := Finset.univ.filter (fun i ↦ 0<m i)
  have hT : ∀ S∈uniformFamily N k,∃ i∈S,i∈T := by
    intro S hs
    by_contra! H
    have hZ : ∑ i∈S,m i=0 := Finset.sum_eq_zero (fun i hi ↦ by
      have h := H i hi
      simp [T] at h
      omega)
    have hcover := hm S hs
    omega
  have hcard := (uniform_support_iff hk hN T).mp hT
  have hsum : T.card≤∑ i,m i := by
    calc
      T.card=∑ _i∈T,(1:ℕ) := by simp
      _≤∑ i∈T,m i := Finset.sum_le_sum (fun i hi ↦ by
        have h := (Finset.mem_filter.mp hi).2
        exact h)
      _≤_ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hl : N-k+1≤tau_b (uniformFamily N k) 1 := by rw [← ht]; exact hcard.trans hsum
  obtain ⟨U,_,hU⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin N)))
    (by simp; omega : N-k+1≤(Finset.univ : Finset (Fin N)).card)
  let v : Fin N → ℕ := fun i ↦ if i∈U then 1 else 0
  have hv : IntegralCover (uniformFamily N k) 1 v := by
    intro S hs
    obtain ⟨i,hi,hU'⟩ := (uniform_support_iff hk hN U).mpr hU.ge S hs
    have hle : v i≤∑ j∈S,v j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    simpa [v,hU'] using hle
  have hvsum : ∑ i,v i=N-k+1 := by simp [v, hU]
  exact le_antisymm (hvsum ▸ tau_b_le hv) hl

theorem uniform_count {N k : ℕ} : (uniformFamily N k).card=N.choose k := by
  simp [uniformFamily,Finset.card_powersetCard]

theorem uniform_occurrence_count {N k : ℕ} (hk : 0<k) (i : Fin N) :
    ((uniformFamily N k).filter (i∈·)).card=(N-1).choose (k-1) := by
  classical
  simpa [uniformFamily,Finset.singleton_subset_iff] using
    Finset.card_filter_powersetCard_subset {i} (Finset.univ : Finset (Fin N)) k
      (Finset.subset_univ _) (by simp; omega)

/-- Actual incidence count in the manuscript: each weight occurs
(N−1 choose k−1) times in the sum of all k-subset constraints. -/
theorem uniform_sum {N k : ℕ} (hk : 0<k) (w : Fin N→ℝ) :
    ∑ S∈uniformFamily N k,∑ i∈S,w i =
      ((N-1).choose (k-1):ℝ)*(∑ i,w i) := by
  classical
  calc
    _ = ∑ S∈uniformFamily N k,∑ i : Fin N, if i∈S then w i else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ i : Fin N, ∑ S∈uniformFamily N k, if i∈S then w i else 0 := Finset.sum_comm
    _ = ∑ i : Fin N, ((N-1).choose (k-1):ℝ)*w i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.sum_filter]
      simp [uniform_occurrence_count hk,nsmul_eq_mul]
    _ = _ := (Finset.mul_sum ..).symm

theorem uniform_tauStar {N k : ℕ} (hk : 0<k) (hN : k≤N) :
    tauStar (uniformFamily N k)=(N:ℝ)/(k:ℝ) := by
  classical
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hv : FractionalCover (uniformFamily N k) (fun _ ↦ (1:ℝ)/k) := by
    refine ⟨fun _ ↦ by positivity,?_⟩
    intro S hs
    rw [Finset.sum_const,nsmul_eq_mul, mem_uniformFamily.mp hs]
    field_simp; norm_num
  have hu := tauStar_le hv
  simp [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv] at hu
  obtain ⟨w,hw,_,ht⟩ := tauStar_attained (uniformFamily N k) (uniform_member_nonempty hk)
  have hcount : (N.choose k:ℝ) ≤ ((N-1).choose (k-1):ℝ)*(∑ i,w i) := by
    rw [← uniform_sum hk w,← uniform_count]
    simpa [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=uniformFamily N k) (fun S hs ↦ hw.2 S hs))
  have hchoose : (N:ℝ)*((N-1).choose (k-1):ℝ) = (N.choose k:ℝ)*(k:ℝ) := by
    have h := Nat.add_one_mul_choose_eq (N-1) (k-1)
    rw [Nat.sub_add_cancel (by omega : 1≤N),Nat.sub_add_cancel (by omega : 1≤k)] at h
    exact_mod_cast h
  have hpos : 0<((N-1).choose (k-1):ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k-1≤N-1)
  have hlo : (N:ℝ)/(k:ℝ)≤tauStar (uniformFamily N k) := by
    rw [← ht, div_le_iff₀ hkR]
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ = (N:ℝ)*((N-1).choose (k-1):ℝ) := by ring
      _ = _ := hchoose
      _ ≤ (((N-1).choose (k-1):ℝ)*(∑ i,w i))*(k:ℝ) := mul_le_mul_of_nonneg_right hcount hkR.le
      _ = _ := by ring
  exact le_antisymm (by simpa [div_eq_mul_inv] using hu) hlo


/-- The asymmetric uniform hypergraph example of Section 5. -/
theorem odd_uniform_values {k : ℕ} (hk : 0<k) :
    tau_b (uniformFamily (2*k-1) k) 1=k ∧
      tauStar (uniformFamily (2*k-1) k)=(2*(k:ℝ)-1)/(k:ℝ) := by
  have hN : k≤2*k-1 := by omega
  constructor
  · rw [uniform_tau_one hk hN]; omega
  · rw [uniform_tauStar hk hN]
    congr 1
    push_cast [Nat.cast_sub (by omega : 1≤2*k)]
    ring

/-- The total number of coordinates in the odd uniform graph is positive. -/
theorem odd_uniform_graph_dimension_positive_coordinates {k : ℕ} :
    1≤(2*k-1)+1 := by
  omega

/-- The old-coordinate count is positive in the odd uniform graph. -/
theorem odd_uniform_graph_dimension_positive_uniform_size {k : ℕ} (hk : 0<k) :
    0<2*k-1 := by
  omega

theorem odd_uniform_graph_dimension {k : ℕ} (hk : 0<k) :
    D_b (separatedCutGraph (X:=ℕ) (odd_uniform_graph_dimension_positive_coordinates (k:=k))
      (anchorCutFamily (uniformFamily (2*k-1) k)
        (odd_uniform_graph_dimension_positive_uniform_size hk) (uniform_member_nonempty hk))) 1 =
      (k+1:ℕ) := by
  rw [anchor_graph_D_b _ _ (uniform_nonempty (by omega)) _, (odd_uniform_values hk).1]
  norm_num [add_comm]

open Filter Topology in
theorem odd_uniform_ratio {k : ℕ} (hk : 0<k) :
    Tendsto (fun b : ℕ ↦ ((b+tau_b (uniformFamily (2*k-1) k) b:ℕ):ℝ)/(b:ℝ))
      atTop (𝓝 (3-1/(k:ℝ))) := by
  have h := anchor_ratio_tendsto (uniformFamily (2*k-1) k) (uniform_member_nonempty hk)
  rw [(odd_uniform_values hk).2] at h
  have hkr : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  convert h using 2
  field_simp
  ring


open Filter Topology in
theorem odd_uniform_graph_ratio {k : ℕ} (hk : 0<k) :
    let G := separatedCutGraph (X:=ℕ) (odd_uniform_graph_dimension_positive_coordinates (k:=k))
      (anchorCutFamily (uniformFamily (2*k-1) k)
        (odd_uniform_graph_dimension_positive_uniform_size hk) (uniform_member_nonempty hk))
    Tendsto (fun b : ℕ ↦ ((D_b G b).toNat:ℝ)/(b:ℝ))
      atTop (𝓝 (3-1/(k:ℝ))) := by
  dsimp only
  apply Tendsto.congr' _ (odd_uniform_ratio hk)
  filter_upwards [] with b
  rw [anchor_graph_D_b _ _ (uniform_nonempty (by omega)) _, ENat.toNat_natCast]


/-- All cuts with two k-element sides, without duplicating complementary sides. -/
noncomputable def balancedCuts (k : ℕ) : CutFamily (2*k) := by
  classical
  exact (fullCoordinateCuts (2*k)).filter (fun D ↦ ∀ S∈D.val,S.card=k)

theorem balanced_sides {k : ℕ} (hk : 0<k) :
    cutSides (balancedCuts k)=uniformFamily (2*k) k := by
  classical
  ext S
  rw [cutSides_mem, mem_uniformFamily]
  constructor
  · rintro ⟨D,hD,hS⟩
    exact (Finset.mem_filter.mp hD).2 S hS
  · intro hs
    have hSc : Sᶜ.card=k := by rw [Finset.card_compl,Fintype.card_fin,hs];omega
    let D := coordinateCutOfSide S (Finset.card_pos.mp (hs.symm ▸ hk)) (Finset.card_pos.mp (hSc.symm ▸ hk))
    refine ⟨D,Finset.mem_filter.mpr ⟨mem_fullCoordinateCuts D,?_⟩,Finset.mem_insert_self _ _⟩
    intro T hT
    change T∈{S,Sᶜ} at hT
    rcases Finset.mem_insert.mp hT with he|he
    · exact he ▸ hs
    · exact Finset.mem_singleton.mp he ▸ hSc

theorem balanced_fractional {k : ℕ} (hk : 0<k) :
    tauStar (cutSides (balancedCuts k))=2 := by
  rw [balanced_sides hk,uniform_tauStar hk (by omega)]
  have hkr : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp

theorem balanced_integral {k : ℕ} (hk : 0<k) :
    tau_b (cutSides (balancedCuts k)) 1=k+1 := by
  rw [balanced_sides hk,uniform_tau_one hk (by omega)]
  omega

/-- Positive coordinate count in the balanced graph example. -/
theorem balanced_graph_dimension_positive_coordinates {k : ℕ} (hk : 0<k) :
    1≤2*k := by
  omega

theorem balanced_graph_dimension {k : ℕ} (hk : 0<k) :
    D_b (separatedCutGraph (X:=ℕ) (balanced_graph_dimension_positive_coordinates hk) (balancedCuts k)) 1=(k+1:ℕ) := by
  rw [separatedCutGraph_D_b,balanced_integral hk]



/-- A family containing all singleton sides requires every coordinate
in each integral transversal. -/
theorem singleton_family_tau_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (hH : ∀ S∈H,S.Nonempty)
    (hsingle : ∀ i : V, {i}∈H) : tau_b H 1=Fintype.card V := by
  obtain ⟨m,hm,ht⟩ := tau_b_attained H 1 hH
  have hl : Fintype.card V≤tau_b H 1 := by
    rw [←ht]
    calc
      Fintype.card V = ∑ _i : V, (1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ by simpa using hm {i} (hsingle i))
  exact le_antisymm (by simpa using tau_b_le (integral_constant_cover H 1 hH)) hl

/-- The same singleton constraints force the fractional value to be
exactly the number of coordinates. -/
theorem singleton_family_tauStar {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (hH : ∀ S∈H,S.Nonempty)
    (hsingle : ∀ i : V, {i}∈H) : tauStar H=(Fintype.card V:ℝ) := by
  obtain ⟨w,hw,_,ht⟩ := tauStar_attained H hH
  have hl : (Fintype.card V:ℝ)≤tauStar H := by
    rw [←ht]
    simpa [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=(Finset.univ : Finset V)) (f:=fun _ ↦ (1:ℝ))
        (fun i _ ↦ by simpa using hw.2 {i} (hsingle i)))
  exact le_antisymm (by simpa using tauStar_le (fractional_one_cover H hH)) hl

theorem full_singleton_side {r : ℕ} (hr : 2≤r) (i : Fin r) :
    ({i} : Finset (Fin r))∈cutSides (fullCoordinateCuts r) := by
  classical
  let _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  obtain ⟨j,hji⟩ := exists_ne i
  let D := coordinateCutOfSide {i} (by simp) ⟨j,by simpa using hji⟩
  exact (cutSides_mem _ _).mpr ⟨D,mem_fullCoordinateCuts D,Finset.mem_insert_self _ _⟩

theorem full_fractional {r : ℕ} (hr : 2≤r) :
    tauStar (cutSides (fullCoordinateCuts r))=r := by
  simpa only [Fintype.card_fin] using singleton_family_tauStar
    (cutSides (fullCoordinateCuts r)) (cutSides_nonempty_members _) (full_singleton_side hr)

/-- In the balanced family the original dimension grows without bound
even though its fractional value remains 2. -/
theorem balanced_unbounded : ∀ M : ℕ, ∃ k, ∃ hk : 0<k,
    M < D_b (separatedCutGraph (X:=ℕ) (balanced_graph_dimension_positive_coordinates hk) (balancedCuts k)) 1 ∧
    tauStar (cutSides (balancedCuts k))=2 := by
  intro M
  refine ⟨M+1,by omega,?_,balanced_fractional (by omega)⟩
  rw [balanced_graph_dimension (by omega : 0<M+1)]
  exact_mod_cast (show M < (M+1)+1 by omega)



open TensorCovering in
theorem full_power_singleton_side {r n : ℕ} (hr : 2≤r) (hn : 0<n) (i : Fin (r^n)) :
    ({i} : Finset (Fin (r^n)))∈cutSides (tensorCuts (fullCoordinateCuts r) n hn) := by
  classical
  let x := (tensorIndex r n).symm i
  let S (j : Fin n) : Finset (Fin r) := {x j}
  have hR : rectangle S∈rectangles (cutSides (fullCoordinateCuts r)) n :=
    mem_rectangles.mpr ⟨S,fun j ↦ full_singleton_side hr (x j),rfl⟩
  apply (tensorSides_iff hn).mpr
  refine ⟨rectangle S,hR,Or.inl ?_⟩
  ext y
  rw [indexedSide_mem]
  simp only [Finset.mem_singleton,rectangle,Fintype.mem_piFinset,S]
  constructor
  · intro h;subst y;intro j;rfl
  · intro h
    apply (tensorIndex r n).symm.injective
    exact funext h

open TensorCovering in
theorem full_power_dimension {r n : ℕ} (hr : 2≤r) :
    tensorDimension (fullCoordinateCuts r) n=r^n := by
  by_cases hn : 0<n
  · rw [tensorDimension_eq _ hn]
    simpa only [Fintype.card_fin] using singleton_family_tau_one _
      (cutSides_nonempty_members _) (full_power_singleton_side hr hn)
  · have he : n=0 := by omega
    subst n
    simp [tensorDimension]

open TensorCovering in
theorem full_power_graph_dimension {r n : ℕ} (hr : 2≤r) (hn : 0<n) :
    D_b (separatedCutGraph (X:=ℕ) (Nat.one_le_pow n r (by omega))
      (tensorCuts (fullCoordinateCuts r) n hn)) 1=(r^n:ℕ) := by
  rw [tensorGraph_D_one _ (by omega) hn,full_power_dimension hr]

open TensorCovering in
theorem full_power_exact_rate {r n : ℕ} (hr : 2≤r) :
    (tensorDimension (fullCoordinateCuts r) n:ℝ)=
      (tauStar (cutSides (fullCoordinateCuts r)))^n := by
  rw [full_power_dimension hr,full_fractional hr,Nat.cast_pow]

open Filter Topology TensorCovering in
theorem balanced_power_rate {k : ℕ} (hk : 0<k) :
    Tendsto (fun n : ℕ ↦ (tensorDimension (balancedCuts k) n : ℝ)^((1:ℝ)/n))
      atTop (𝓝 2) := by
  have hS : (cutSides (balancedCuts k)).Nonempty := by
    rw [balanced_sides hk]
    exact uniform_nonempty (by omega)
  have hA : (balancedCuts k).Nonempty := by
    obtain ⟨S,hS⟩ := hS
    obtain ⟨D,hD,_⟩ := (cutSides_mem _ S).mp hS
    exact ⟨D,hD⟩
  simpa only [balanced_fractional hk] using tensor_rate_limit (balancedCuts k) hA


end TensorExamples
end OrdinalGraphEmbeddings
