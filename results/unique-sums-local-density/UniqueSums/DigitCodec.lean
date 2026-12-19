module

public import UniqueSums.DigitGeometry

@[expose] public section

/-! # Realizing finite integer inputs by causal binary outputs
Free positions read the input word in order. Only active reservations copy a bit at a
nonfree position. A different active request needs a different nonzero switch input, so even
though requests are globally infinite, the output is an ordinary nonnegative integer. -/
namespace UniqueSums
open scoped Classical
namespace BitSchedule
variable {r : ℕ} {o : ℕ→Fin r} {i : Fin r} {m : ℕ→ℕ→ℕ}
local notation "s" => freeCount o i
local notation "p" => fun a : Request m => switchBit o i (reqTop a)
local notation "d" => reqLabelLen (m:=m) s
variable (E : BitSchedule o i m)

def active (v : ℕ) (a : Request m) : Prop := v%2^(d a)=(E.label a).val ∧ v.testBit (s (p a))

def writes (v j : ℕ) : Prop :=
  if o j=i then v.testBit (s j)=true else ∃ a : Request m,
    E.active v a ∧ reqTop a≤j ∧ j<rh a ∧ v.testBit (copyRank (o:=o) (i:=i) a j)

theorem active_separate {a b : Request m} {v : ℕ} (hab : a≠b) (ha : E.active v a)
    (hb : E.active v b) : Disjoint (Finset.Ico (p a) (rh a)) (Finset.Ico (p b) (rh b)) :=
  E.compat a b hab v ha.1 hb.1

theorem active_finite (v : ℕ) : {a | E.active v a}.Finite := by
  apply Set.Finite.of_injOn (f:=fun a : Request m => s (p a))
      (t:=(↑(Finset.equivBitIndices v) : Set ℕ)) _ _ (Finset.finite_toSet _)
  · intro a ha; simpa [Finset.equivBitIndices_apply] using ha.2
  · intro a ha b hb he
    obtain ⟨hpa,hoa,_,_,hta⟩ := E.top_geometry a
    obtain ⟨hpb,hob,_,_,htb⟩ := E.top_geometry b
    have hp := free_rank_eq o hoa hob he
    by_contra hne
    exact Finset.disjoint_left.mp (E.active_separate hne ha hb)
      (Finset.mem_Ico.mpr ⟨le_rfl,lt_trans hpa hta⟩) (Finset.mem_Ico.mpr ⟨hp.ge, hp ▸ lt_trans hpb htb⟩)

theorem writes_finite (v : ℕ) : {j | E.writes v j}.Finite := by
  let F := {j | o j=i ∧ v.testBit (s j)}
  have hf : F.Finite := by
    apply Set.Finite.of_injOn (f:=s) (t:=(↑(Finset.equivBitIndices v) : Set ℕ)) _ _ (Finset.finite_toSet _)
    · intro j hj; simpa [Finset.equivBitIndices_apply] using hj.2
    · intro j hj l hl he; exact free_rank_eq o hj.1 hl.1 he
  have hc := (E.active_finite v).biUnion (fun a _ => Set.finite_Ico (reqTop a) (rh a))
  apply (hf.union hc).subset
  intro j hj
  change E.writes v j at hj
  unfold writes at hj
  split at hj
  next ho => exact Or.inl ⟨ho,hj⟩
  next _ =>
    obtain ⟨a,ha,hl,hr,_⟩ := hj
    exact Or.inr (Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,hl,hr⟩⟩)

noncomputable def encode (v : ℕ) := Finset.equivBitIndices.symm (E.writes_finite v).toFinset

theorem encode_bits (v j : ℕ) : (E.encode v).testBit j ↔ E.writes v j := by
  have he := Finset.equivBitIndices.apply_symm_apply (E.writes_finite v).toFinset
  have H : j∈Finset.equivBitIndices (E.encode v) ↔ j∈(E.writes_finite v).toFinset := by
    rw [encode,he]
  simpa [Finset.equivBitIndices_apply] using H

theorem encode_free (v : ℕ) {j : ℕ} (hj : o j=i) : (E.encode v).testBit j=v.testBit (s j) := by
  exact Bool.eq_iff_iff.mpr (by simpa [writes,hj] using E.encode_bits v j)

private theorem residue_same {v w L : ℕ} (H : ∀ j<L,v.testBit j=w.testBit j) : v%2^L=w%2^L := by
  apply Nat.eq_of_testBit_eq
  intro j; by_cases hj : j<L <;> simp [Nat.testBit_mod_two_pow,hj,H]

theorem write_nonfree_transfer {v w j : ℕ} (hj : o j≠i)
    (H : ∀ b<s j,v.testBit b=w.testBit b) (hw : E.writes v j) : E.writes w j := by
  simp only [writes,ite_eq_right hj] at hw ⊢
  obtain ⟨a,ha,ht,hn,hb⟩ := hw
  have ⟨hp,ho,hr,hd,_⟩ := E.top_geometry a
  have hps := free_strict o ho (show p a<j from lt_of_lt_of_le hp ht)
  have hc := E.copy_bounds a ht hn hj
  refine ⟨a,⟨?_,?_⟩,ht,hn,?_⟩
  · rw [←residue_same (v:=v) (w:=w) (L:=d a) (fun b hb => H b (by omega))]
    exact ha.1
  · rw [←H _ hps]; exact ha.2
  · rw [←H _ (lt_trans hc.2 hps)]; exact hb

def outputs : Set ℕ := {x | 0<x ∧ ∃ v, E.encode v=x}

/-- The first differing output digit of every unequal pair belongs to this coordinate's set,
since nonfree digits read only strictly earlier free digits. -/
theorem output_supported {a b : ℕ} (ha : a∈E.outputs) (hb : b∈E.outputs) (hab : a≠b) :
    o (padicValInt 2 ((a:ℤ)-b))=i := by
  apply first_bit_mem_of_causal (A:=E.outputs) (S:={j | o j=i}) _ ha hb hab
  rintro ⟨_,_,v,rfl⟩ ⟨_,_,w,rfl⟩ j hj hh
  change o j≠i at hj
  have hinput (l) (hl : l<s j) : v.testBit l=w.testBit l := by
    obtain ⟨t,ht,ho,he⟩ := rank_surject_below o i j l hl
    obtain h := hh t ht ho
    simpa [E.encode_free v ho,E.encode_free w ho,he] using h
  apply Bool.eq_iff_iff.mpr
  rw [E.encode_bits,E.encode_bits]
  exact ⟨E.write_nonfree_transfer hj hinput,E.write_nonfree_transfer hj (fun l h => (hinput l h).symm)⟩

end BitSchedule
end UniqueSums
