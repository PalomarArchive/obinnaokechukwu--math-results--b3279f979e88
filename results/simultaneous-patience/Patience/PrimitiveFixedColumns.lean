module
public import Patience.PrimitiveExistence

/-! # The literal last-65-column placement of the primitive-matrix lemma

The downstream amplifier only needs at most 65 exceptional columns. This version
records where they are in the chronological matrix used to witness the lemma. -/

namespace Patience.Primitive
open Matrix Real Filter Rates

public theorem primitive_matrix_last65 : ∃ D : ℝ, 0≤D ∧ ∃ H : ℕ, ∀ h q : ℕ, H≤h → 0<h →
    Orders.Available h → 0<q → log (q:ℝ)≤h →
    ∃ B : Matrix (Fin h) (Fin (h+1)) ℤ, Finset.univ.gcd (minor B)=1 ∧
      (∀ j : Fin (h+1), j.val<h-64 → ∀ i, 0≤B i j ∧ B i j≤(q:ℤ)) ∧
      (∀ j : Fin (h+1), h-64≤j.val → ∀ i, 0≤B i j ∧ B i j<(h:ℤ)^20) ∧
      (B.submatrix id Fin.castSucc).det ≠ 0 ∧
      Upper.phi q h-D*log (2*(h:ℝ))*log (2*(h:ℝ)*q) ≤ Real.log |((B.submatrix id Fin.castSucc).det:ℝ)| := by
  classical
  let K : ℝ := 2^44
  obtain ⟨D,hD,hvol⟩ := last_volume_available K le_rfl
  obtain ⟨H,hH⟩ := eventually_atTop.1
    (hvol.and (eventually_room.and ((eventually_trial K le_rfl).and eventually_joint_slack)))
  refine ⟨D,hD,H,?_⟩
  intro h q hH' hh ha hq hlq
  obtain ⟨hW,hr,⟨hu,hu',heq⟩,hbudget⟩ := hH h hH'
  let u := trial K h
  have hunit : u≤1 := hu'.trans (by norm_num)
  obtain ⟨S,hSv⟩ := hW hh hu.le hunit ha
  let μ := experiment (s:=sparseCount h) (t:=binaryCount h) (f:=65) hh u hu.le hunit
  have hstage := stage_sizes hr
  have hk : (2:ℝ)^44*log h≤u*h := heq.le
  have hlow : 1024*log h≤u*h := (mul_le_mul_of_nonneg_right
    (by norm_num : (1024:ℝ)≤2^44) (zero_le_one.trans hr.logOne)).trans hk
  have hA := hSv q hq
  have hB := support_path_bound (t:=binaryCount h) (f:=65) hr.large hq hlq hstage.2.2.1 S u hu hu' hlow
  have hC := large_failure hr hq hlq S u hu hu' hk
  have hP := small_prime_prefix_probability (q:=q) hr S u hu hu' hk
  have hE := LastRank.small_primes_chronological (t:=binaryCount h) hh u hu.le hunit q S
  obtain ⟨x,hnv,hgood,hL,hshort,hwide⟩ := avoids_five μ _ _ _ _ _ hA hB hC hP hE hbudget
  let V := Upper.phi q h-D*log (2*(h:ℝ))*log (2*(h:ℝ)*q)
  have hn : (headMatrix (path q S x) h).det≠0 := fun e => hnv (Or.inl e)
  have hv : V≤log |((headMatrix (path q S x) h).det:ℝ)| := le_of_not_gt (fun e => hnv (Or.inr e))
  have h64 : 64≤h := by obtain ⟨ht,ht',_⟩ := hstage; omega
  let B := headMatrix (path q S x) (h+1)
  have hm := rank_from_events h64 hstage.2.2.2.1 S x hn hgood hL hshort hwide
  refine ⟨B,(primitive_iff_modular_rank B).mpr hm,?_,?_,hn,hv⟩
  · intro j hj i
    obtain ⟨a,ha⟩ := exists_phase_at (s:=sparseCount h) (t:=binaryCount h) (f:=65)
      (r:=j.val) (by rw [hstage.2.2.2.2]; exact j.isLt)
    change 0≤path q S x j.val i ∧ path q S x j.val i≤(q:ℤ)
    rw [←ha]
    change 0≤chronological (sampledMatrix q S x).col (timeOf a) i ∧
      chronological (sampledMatrix q S x).col (timeOf a) i≤(q:ℤ)
    rw [chronological_at]
    rcases a with c | c | c
    · exact (sampled_grid hq S x i).1 c
    · exact (sampled_grid hq S x i).2.1 c
    · have he : sparseCount h+binaryCount h+c.val = j.val := ha
      have := hstage.2.2.2.1
      omega
  · intro j hj i
    let c : Fin 65 := ⟨j.val-(h-64),by have := j.isLt; omega⟩
    let a : Stages h := .inr (.inr c)
    have he : timeOf a = j.val := by
      change sparseCount h+binaryCount h+(j.val-(h-64))=j.val
      rw [hstage.2.2.2.1]; omega
    change 0≤path q S x j.val i ∧ path q S x j.val i<(h:ℤ)^20
    rw [←he]
    change 0≤chronological (sampledMatrix q S x).col (timeOf a) i ∧
      chronological (sampledMatrix q S x).col (timeOf a) i<(h:ℤ)^20
    rw [chronological_at]
    exact (sampled_grid hq S x i).2.2 c

end Patience.Primitive
