module

public import UniqueSums.WordProjection

@[expose] public section

/-! # Counting words whose reservations reach the top bits
Only finitely many labels need to be charged: choose one actual witness for every
bad word, then count its cylinder and sum the finite point-load inequality. -/
namespace UniqueSums
open scoped BigOperators Classical

theorem finite_event_cover {ι : Type*} (W : Finset ℕ) (event : ℕ→ι→Prop)
    (P : ι→ℝ) (B : ℝ) (hit : ∀ v∈W, ∃ a,event v a)
    (per : ∀ a (U : Finset ℕ), U⊆W → (∀ v∈U,event v a) → (U.card:ℝ)≤P a)
    (total : ∀ T : Finset ι,(∀ a∈T,∃ v∈W,event v a) → ∑ a∈T,P a≤B) : (W.card:ℝ)≤B := by
  classical
  let f:=fun v : W => (hit v.val v.property).choose
  let T:=W.attach.image f
  let V:=fun a : ι => W.filter (event · a)
  have hT (a) (ha : a∈T) : ∃ v∈W,event v a := by
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp ha; exact ⟨v.val,v.property,(hit v.val v.property).choose_spec⟩
  have hs : W⊆T.biUnion V := by
    intro v hv; let z : W:=⟨v,hv⟩
    exact Finset.mem_biUnion.mpr ⟨f z,Finset.mem_image_of_mem f (Finset.mem_attach ..),
      Finset.mem_filter.mpr ⟨hv,(hit v hv).choose_spec⟩⟩
  have H1 := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  have H2 : (W.card:ℝ)≤∑ a∈T,((V a).card:ℝ) := by exact_mod_cast H1
  exact (H2.trans (Finset.sum_le_sum (fun a _ => per a _ (Finset.filter_subset ..) (fun _ h=>(Finset.mem_filter.mp h).2)))).trans (total T hT)

def highChange {r : ℕ} (o : ℕ→Fin r) (i : Fin r) (run : ℕ→ℕ) (N L v : ℕ) : Prop :=
  ∃ j,N-L≤j ∧ o j≠i ∧ (run v).testBit j=true

namespace BitSchedule
variable {r : ℕ} {o : ℕ→Fin r} {i : Fin r} {m : ℕ→ℕ→ℕ}
local notation "s" => freeCount o i
local notation "p" => fun a : Request m => switchBit o i (reqTop a)
local notation "d" => reqLabelLen (m:=m) s
variable (E : BitSchedule o i m)

noncomputable def rawRun (v : ℕ) := E.encode (projectWord o i v)

theorem raw_owned (v : ℕ) {j : ℕ} (h : o j=i) : (E.rawRun v).testBit j=v.testBit j := by
  rw [rawRun,E.encode_free _ h,project_free _ _ h]

theorem switch_below {N v : ℕ} (hv : v<2^N) (a : Request m)
    (ha : E.active (projectWord o i v) a) : p a<N := by
  have h:=ha.2; rw [project_free o v (E.top_geometry a).2.1] at h
  by_contra! hn
  have hz := Nat.testBit_eq_false_of_lt (hv.trans_le (Nat.pow_le_pow_right (by decide) hn))
  simp [hz] at h

theorem high_witness {N L v : ℕ} (hv : v<2^N) (hN : 0<N) (hL : 0<L)
    (hh : highChange o i E.rawRun N L v) :
    ∃ t∈Finset.Ico (N-L) N,∃ a : Request m, E.active (projectWord o i v) a ∧ p a≤t ∧ t<rh a := by
  obtain ⟨j,hj,ho,hbit⟩:=hh
  have hb := (E.encode_bits _ _).mp hbit
  simp only [writes,ite_eq_right ho] at hb
  obtain ⟨a,ha,hl,hr,_⟩:=hb
  have hp := E.switch_below hv a ha
  let t:=max (p a) (N-L)
  have hpt := (E.top_geometry a).1
  exact ⟨t,Finset.mem_Ico.mpr ⟨le_max_right ..,max_lt hp (by omega)⟩,a,ha,le_max_left ..,max_lt (by omega) (by omega)⟩

theorem reservation_bad_bound {η : ℝ} (hs : Sparse o i m η)
    (N L : ℕ) (hN : 0<N) (hL : 0<L) (W : Finset ℕ) (hw : W⊆Finset.range (2^N))
    (bad : ∀ v∈W, highChange o i E.rawRun N L v) :
    (W.card:ℝ) ≤ (2:ℝ)^N*(L:ℝ)*η := by
  classical
  let I:=Finset.Ico (N-L) N
  let ev (v t : ℕ) := t∈I ∧ ∃ a : Request m, E.active (projectWord o i v) a ∧ p a≤t ∧ t<rh a
  have hη : 0≤η := by simpa using hs 0 ∅ (by simp)
  apply finite_event_cover W ev (fun _ => (2:ℝ)^N*η) _ (fun v hv=>E.high_witness (Finset.mem_range.mp (hw hv)) hN hL (bad v hv))
  · intro t U hU hhit
    let ev' (v : ℕ) (a : Request m) := E.active (projectWord o i v) a ∧ p a≤t ∧ t<rh a
    apply finite_event_cover U ev' (fun a => (2:ℝ)^N*((2:ℝ)^(d a))⁻¹) _
      (fun v hv=>(hhit v hv).2)
    · intro a V hV hAll
      by_cases H : V.Nonempty
      · obtain ⟨v,hv⟩:=H
        have hp:=E.switch_below (Finset.mem_range.mp (hw (hU (hV hv)))) a (hAll v hv).1
        have hd := (E.top_geometry a).2.2.2.1
        have hmono := freeCount_mono o i hp.le
        have hdN : d a≤s N := by dsimp only at *; omega
        have H' := prefix_cylinder o i N (d a) (E.label a).val hdN V ((hV.trans hU).trans hw) (fun w h => (hAll w h).1.1)
        have hdn := hdN.trans (freeCount_le o i N)
        have eq : (2:ℝ)^(N-d a)=(2:ℝ)^N*((2:ℝ)^(d a))⁻¹ := by
          rw [←div_eq_mul_inv,eq_div_iff (by positivity),←pow_add,Nat.sub_add_cancel hdn]
        rw [←eq]; exact_mod_cast H'
      · rw [Finset.not_nonempty_iff_eq_empty.mp H]; simp
    · intro T HT; rw [←Finset.mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply hs; intro a ha; obtain ⟨v,hv,H⟩:=HT a ha; exact H.2
  · intro T hT
    have hsub : T⊆I := by intro t ht; obtain ⟨_,_,H⟩:=hT t ht; exact H.1
    have hcard : T.card≤L := (Finset.card_le_card hsub).trans (by simp [I]; omega)
    rw [Finset.sum_const,nsmul_eq_mul]
    have H:=mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (T.card:ℝ)≤L) (by positivity : 0≤(2:ℝ)^N*η)
    linarith only [H]
end BitSchedule
end UniqueSums
