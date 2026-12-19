module

public import UniqueSums.ReservationSchedule
public import Mathlib.Combinatorics.Colex

@[expose] public section

/-! # Which input bit writes a given output position?
Ranks count free positions strictly below a site.  A reservation divides input ranks into a
label, a disjoint set of copied data bits, the switch, and the free data in the top block.
The address of each top position is different; no address touches the label or switch. -/
namespace UniqueSums
open scoped Classical

theorem free_rank_eq {r} (o : ℕ→Fin r) {i : Fin r} {p q : ℕ} (hp : o p=i) (hq : o q=i)
    (he : freeCount o i p=freeCount o i q) : p=q := by
  rcases lt_trichotomy p q with h|h|h
  · have := free_strict o hp h; omega
  · exact h
  · have := free_strict o hq h; omega

theorem rank_surject_below {r} (o : ℕ→Fin r) (i : Fin r) (j : ℕ) :
    ∀ l<freeCount o i j, ∃ p<j, o p=i ∧ freeCount o i p=l := by
  induction j with
  | zero => simp [freeCount]
  | succ j ih =>
    intro l hl; rw [freeCount_succ] at hl
    by_cases h : l<freeCount o i j
    · obtain ⟨p,hp,ho,he⟩ := ih l h; exact ⟨p,by omega,ho,he⟩
    · split at hl
      next ho => exact ⟨j,by omega,ho,by omega⟩
      next => omega

theorem nonfree_strict {r} (o : ℕ→Fin r) {i : Fin r} {p q : ℕ} (hp : o p≠i) (hpq : p<q) :
    p-freeCount o i p < q-freeCount o i q := by
  have H := complement_mono o i (show p+1 ≤ q by omega)
  change p+1-freeCount o i (p+1) ≤ q-freeCount o i q at H
  rw [freeCount_succ,ite_eq_right hp] at H
  have := freeCount_le o i p
  omega

/-- Assigned actual requests, not an assumption in the final theorem:
`assign_reservations` constructs the last (compatibility) field. -/
structure BitSchedule {r : ℕ} (o : ℕ→Fin r) (i : Fin r) (m : ℕ→ℕ→ℕ) where
  room : ∀ a : Request m, rk a+1≤freeCount o i (rh a)
  label : (a : Request m) → Fin (2^(reqLabelLen (freeCount o i) a))
  compat : ∀ (a b : Request m), a≠b → ∀ v : ℕ,
    v%2^(reqLabelLen (freeCount o i) a)=(label a).val →
    v%2^(reqLabelLen (freeCount o i) b)=(label b).val →
    Disjoint (Finset.Ico (switchBit o i (reqTop a)) (rh a))
      (Finset.Ico (switchBit o i (reqTop b)) (rh b))

namespace BitSchedule
variable {r : ℕ} {o : ℕ→Fin r} {i : Fin r} {m : ℕ→ℕ→ℕ}
variable (E : BitSchedule o i m)
include E
local notation "s" => freeCount o i
local notation "p" => fun a : Request m => switchBit o i (reqTop a)
local notation "d" => reqLabelLen (m:=m) s
local notation "cf" => fun j : ℕ => j-s j

theorem top_geometry (a : Request m) :
    p a<reqTop a ∧ o (p a)=i ∧ s (reqTop a)=s (p a)+1 ∧
    d a+(cf (rh a)-cf (reqTop a))=s (p a) ∧ reqTop a<rh a := by
  have hk : 1≤rk a := a.property.1
  have hkn : rk a≤rh a := a.property.2.1
  have hroom := E.room a
  have hle := freeCount_le o i (rh a)
  have htle := freeCount_le o i (reqTop a)
  have hc := complement_mono o i (show reqTop a ≤ rh a by exact Nat.sub_le ..)
  change cf (reqTop a) ≤ cf (rh a) at hc
  have he : reqTop a+rk a=rh a := Nat.sub_add_cancel hkn
  have htpos : 0<s (reqTop a) := by dsimp only at hc; omega
  obtain ⟨h1,h2,h3⟩ := switch_exact o i htpos
  refine ⟨h1,h2,h3,?_,by omega⟩
  change (s (rh a)-rk a-1)+((rh a-s (rh a))-(reqTop a-s (reqTop a)))=s (switchBit o i (reqTop a))
  dsimp only at *; omega

omit E in
def copyRank (a : Request m) (j : ℕ) := d a+(cf j-cf (reqTop a))
omit E in
def address (a : Request m) (j : ℕ) := if o j=i then s j else copyRank (o:=o) (i:=i) a j

theorem copy_bounds (a : Request m) {j : ℕ} (ht : reqTop a≤j) (hn : j<rh a) (hj : o j≠i) :
    d a ≤ copyRank (o:=o) (i:=i) a j ∧ copyRank (o:=o) (i:=i) a j < s (p a) := by
  have hc := nonfree_strict o hj hn
  have hl := complement_mono o i ht
  have hg := (E.top_geometry a).2.2.2.1
  change cf (reqTop a)≤cf j at hl
  dsimp only [copyRank] at *; omega

theorem address_bounds (a : Request m) {j : ℕ} (ht : reqTop a≤j) (hn : j<rh a) :
    d a ≤ address (o:=o) (i:=i) a j ∧ address (o:=o) (i:=i) a j ≠ s (p a) ∧
    address (o:=o) (i:=i) a j < s (rh a) := by
  obtain ⟨hp,ho,hr,hd,_⟩ := E.top_geometry a
  have hmon := freeCount_mono o i ht
  have hpn := free_strict o ho (show p a<rh a by omega)
  unfold address
  by_cases hi : o j=i
  · rw [ite_eq_left hi]; have hjn:=free_strict o hi hn; omega
  · rw [ite_eq_right hi]; have := E.copy_bounds a ht hn hi; omega

theorem address_inj (a : Request m) : Set.InjOn (address (o:=o) (i:=i) a) (Set.Ico (reqTop a) (rh a)) := by
  intro j hj l hl he
  have kj := freeCount_mono o i hj.1; have kl := freeCount_mono o i hl.1
  have hr := (E.top_geometry a).2.2.1
  by_cases hjf : o j=i <;> by_cases hlf : o l=i
  · exact free_rank_eq o hjf hlf (by simpa [address,hjf,hlf] using he)
  · have h := E.copy_bounds a hl.1 hl.2 hlf; simp only [address,ite_eq_left hjf,ite_eq_right hlf] at he; omega
  · have h := E.copy_bounds a hj.1 hj.2 hjf; simp only [address,ite_eq_right hjf,ite_eq_left hlf] at he; omega
  · simp only [address,ite_eq_right hjf,ite_eq_right hlf,copyRank] at he
    have hmj := complement_mono o i hj.1; have hml := complement_mono o i hl.1
    change cf (reqTop a)≤cf j at hmj; change cf (reqTop a)≤cf l at hml
    rcases lt_trichotomy j l with h|h|h
    · have := nonfree_strict o hjf h; dsimp only at *; omega
    · exact h
    · have := nonfree_strict o hlf h; dsimp only at *; omega

end BitSchedule
end UniqueSums
