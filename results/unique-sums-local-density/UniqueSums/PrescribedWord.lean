module

public import UniqueSums.DigitCodec

@[expose] public section

/-! # A prescribed top word is actually realized
The free input consists of the prefix, the switch, and exactly the nonzero prescribed
top bits at their injective addresses. All higher input bits are zero. -/
namespace UniqueSums
open scoped Classical
theorem nat_lt_two_pow_of_high_zero (v n : ℕ) (hz : ∀ j≥n,v.testBit j=false) : v<2^n := by
  have he : v%2^n=v := by
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j<n
    · simp [Nat.testBit_mod_two_pow,hj]
    · simp [Nat.testBit_mod_two_pow,hj,hz j (by omega : n≤j)]
  rw [←he]; exact Nat.mod_lt _ (by positivity)

namespace BitSchedule
variable {r : ℕ} {o : ℕ→Fin r} {i : Fin r} {m : ℕ→ℕ→ℕ}
local notation "s" => freeCount o i
local notation "p" => fun a : Request m => switchBit o i (reqTop a)
local notation "d" => reqLabelLen (m:=m) s
local notation "addr" => address (o:=o) (i:=i)
variable (E : BitSchedule o i m)

noncomputable def wordInput (a : Request m) (y : ℕ) : ℕ :=
  Finset.equivBitIndices.symm ((Finset.equivBitIndices (E.label a).val ∪ {s (p a)}) ∪
    (((Finset.Ico (reqTop a) (rh a)).filter fun j => y.testBit (j-reqTop a)).image (addr a)))

theorem word_bits (a : Request m) (y z : ℕ) : (E.wordInput a y).testBit z ↔
    (E.label a).val.testBit z ∨ z=s (p a) ∨
    ∃ j, reqTop a≤j ∧ j<rh a ∧ y.testBit (j-reqTop a) ∧ addr a j=z := by
  have h (W : Finset ℕ) : (Finset.equivBitIndices.symm W).testBit z ↔ z ∈ W := by
    have H := Finset.equivBitIndices.apply_symm_apply W
    have he : z∈Finset.equivBitIndices (Finset.equivBitIndices.symm W) ↔ z∈W := by rw [H]
    simpa only [Finset.equivBitIndices_apply,List.mem_toFinset,Nat.mem_bitIndices] using he
  unfold wordInput; rw [h]
  simp only [Finset.mem_union,Finset.equivBitIndices_apply,List.mem_toFinset,Nat.mem_bitIndices,
    Finset.mem_singleton,Finset.mem_image,Finset.mem_filter,Finset.mem_Ico]
  simp only [and_assoc,or_assoc]

theorem word_active (a : Request m) (y : ℕ) : E.active (E.wordInput a y) a := by
  obtain ⟨_,_,_,hd,_⟩:=E.top_geometry a
  refine ⟨?_,(E.word_bits a y _).2 (Or.inr (Or.inl rfl))⟩
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j<d a
  · simp only [decide_eq_true_eq.mpr hj,Bool.true_and]
    apply Bool.eq_iff_iff.mpr; rw [E.word_bits]
    constructor
    · rintro (h|h|⟨l,ht,hn,_,hh⟩)
      · exact h
      · dsimp only at *; omega
      · have H := (E.address_bounds a ht hn).1; omega
    · exact Or.inl
  · have hz := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (E.label a).isLt (Nat.pow_le_pow_right (by decide) (by omega : d a≤j)))
    simp [hj,hz]

theorem word_data (a : Request m) (y : ℕ) {j : ℕ} (ht : reqTop a≤j) (hn : j<rh a) :
    (E.wordInput a y).testBit (addr a j)=y.testBit (j-reqTop a) := by
  obtain ⟨hlo,hne,_⟩ := E.address_bounds a ht hn
  have hz := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (E.label a).isLt (Nat.pow_le_pow_right (by decide) hlo))
  apply Bool.eq_iff_iff.mpr; rw [E.word_bits]
  constructor
  · rintro (h|h|⟨l,htl,hnl,hy,he⟩)
    · simp [hz] at h
    · exact False.elim (hne h)
    · obtain rfl := E.address_inj a (Set.mem_Ico.mpr ⟨htl,hnl⟩) (Set.mem_Ico.mpr ⟨ht,hn⟩) he
      exact hy
  · intro h; exact Or.inr (Or.inr ⟨j,ht,hn,h,rfl⟩)

theorem word_bounded (a : Request m) (y : ℕ) {j : ℕ} (hn : s (rh a)≤j) :
    (E.wordInput a y).testBit j=false := by
  obtain ⟨hp,ho,_,hd,ht⟩ := E.top_geometry a
  have hps:=free_strict o ho (lt_trans hp ht)
  have hdj : d a≤j := by dsimp only at *; omega
  have hz := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (E.label a).isLt (Nat.pow_le_pow_right (by decide) hdj))
  apply Bool.eq_false_iff.mpr; intro H
  rcases (E.word_bits a y j).mp H with h|h|⟨l,hl,hr,_,he⟩
  · simp [hz] at h
  · dsimp only at *; omega
  · have H := (E.address_bounds a hl hr).2.2; omega

end BitSchedule
end UniqueSums
