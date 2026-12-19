module

public import Shellsort.Inversions

@[expose] public section

/-! # A chain-neighbor comparator and its exact inversion cost
The comparator applies to ordinary arrays over an arbitrary linear order.
Only its own pair can change the inversion *count*. Other position-pairs can
move when one of their endpoints swaps, and we account for this by a bijection.
-/

open Finset
namespace Shellsort

structure Gate (n h : ℕ) where
  lo : Fin n
  hi : Fin n
  step : hi.val = lo.val + h

namespace Gate
variable {n h : ℕ} {α : Type*} [LinearOrder α]
def exchanged (e : Gate n h) (A : Fin n → α) : Fin n → α :=
  A ∘ Equiv.swap e.lo e.hi

def run (e : Gate n h) (A : Fin n → α) : Fin n → α :=
  if A e.hi < A e.lo then e.exchanged A else A

theorem run_ordered (e : Gate n h) {A : Fin n → α} (ho : GapOrdered h A) : e.run A = A := by
  simp [run, not_lt_of_ge (ho _ _ e.step)]

private theorem swap_mod (e : Gate n h) (z : Fin n) :
    (Equiv.swap e.lo e.hi z).val ≡ z.val [MOD h] := by
  have base : e.lo.val ≡ e.hi.val [MOD h] := by
    rw [e.step]; change e.lo.val % h = (e.lo.val+h)%h; simp
  by_cases h₁ : z=e.lo; · subst z; simpa using base.symm
  by_cases h₂ : z=e.hi; · subst z; simpa using base
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

private theorem swap_preserves_lt (e : Gate n h) {i j : Fin n}
    (hij : i<j) (hd : h ∣ j.val-i.val) (hpair : (i,j) ≠ (e.lo,e.hi)) :
    Equiv.swap e.lo e.hi i < Equiv.swap e.lo e.hi j := by
  have hstep := e.step
  have hLt : i.val < j.val := hij
  have hdist := Nat.le_of_dvd (show 0<j.val-i.val by omega) hd
  have N (x y : Fin n) (hne : x ≠ y) : x.val ≠ y.val := fun hh => hne (Fin.ext hh)
  by_cases h₁ : i=e.lo
  · subst i; rw [Equiv.swap_apply_left]
    have hn : j ≠ e.hi := fun he => hpair (by rw [he])
    rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt hij) hn]
    change e.hi.val < j.val; have := N _ _ hn; omega
  by_cases h₂ : i=e.hi
  · subst i; rw [Equiv.swap_apply_right]
    have h' : j ≠ e.lo := by intro he; subst j; omega
    rw [Equiv.swap_apply_of_ne_of_ne h' (ne_of_gt hij)]
    change e.lo.val < j.val; omega
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  by_cases h₃ : j=e.lo
  · subst j; rw [Equiv.swap_apply_left]; change i.val < e.hi.val; omega
  by_cases h₄ : j=e.hi
  · subst j; rw [Equiv.swap_apply_right]; change i.val < e.lo.val; have := N _ _ h₁; omega
  rwa [Equiv.swap_apply_of_ne_of_ne h₃ h₄]

private theorem erase_count_mono (e : Gate n h) (A : Fin n → α) :
    ((invPairs h A).erase (e.lo,e.hi)).card ≤ ((invPairs h (e.exchanged A)).erase (e.lo,e.hi)).card := by
  let s := Equiv.swap e.lo e.hi
  let f := fun ij : Fin n × Fin n => (s ij.1,s ij.2)
  apply card_le_card_of_injOn f
  · rintro ⟨i,j⟩ hh
    obtain ⟨hne,hin⟩ := mem_erase.1 hh
    simp only [invPairs,mem_filter] at hin
    obtain ⟨_,hij,hd,ha⟩ := hin
    have hl := e.swap_preserves_lt (show i<j from hij) hd hne
    apply mem_erase.2
    constructor
    · intro he
      have hi : s i = e.lo := congrArg Prod.fst he
      have hj : s j = e.hi := congrArg Prod.snd he
      have ei : i=e.hi := by simpa [s] using congrArg s hi
      have ej : j=e.lo := by simpa [s] using congrArg s hj
      have hs := e.step; subst i; subst j; omega
    · simp only [invPairs,mem_filter]
      refine ⟨mem_univ _, hl, ?_, ?_⟩
      · exact (Nat.modEq_iff_dvd' (show (s i).val ≤ (s j).val from hl.le)).1
          ((e.swap_mod i).trans (((Nat.modEq_iff_dvd' hij.le).2 hd).trans (e.swap_mod j).symm))
      · simpa [f,s,exchanged] using ha
  · intro x _ y _ he
    exact Prod.ext (s.injective (congrArg Prod.fst he)) (s.injective (congrArg Prod.snd he))

theorem exact_drop (e : Gate n h) (hp : 0<h) (A : Fin n → α) (hbad : A e.hi < A e.lo) :
    invCount h A = invCount h (e.run A)+1 := by
  have hlt : e.lo.val < e.hi.val := by rw [e.step]; omega
  have hin : (e.lo,e.hi) ∈ invPairs h A := by
    simp only [invPairs,mem_filter]; exact ⟨mem_univ _,hlt,by simp [e.step],hbad⟩
  have hout : (e.lo,e.hi) ∉ invPairs h (e.exchanged A) := by
    simp only [invPairs,mem_filter]; intro H
    have H' := H.2.2.2
    exact (not_lt_of_gt hbad) (by simpa [exchanged] using H')
  have h₁ := e.erase_count_mono A
  have h₂ := e.erase_count_mono (e.exchanged A)
  have he : e.exchanged (e.exchanged A)=A := by ext x; simp [exchanged]
  rw [he, erase_eq_of_notMem hout] at h₂
  rw [erase_eq_of_notMem hout] at h₁
  simp only [run, hbad, ↓reduceIte]; change (invPairs h A).card = _+1
  rw [←card_erase_add_one hin,le_antisymm h₁ h₂]; rfl

theorem count_le_after_add_one (e : Gate n h) (hp : 0<h) (A : Fin n → α) :
    invCount h A ≤ invCount h (e.run A)+1 := by
  by_cases hb : A e.hi < A e.lo
  · exact (e.exact_drop hp A hb).le
  · simp [run,hb]

end Gate
end Shellsort
