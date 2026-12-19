module

public import Shellsort.ChainPersistence

@[expose] public section

/-! # The two parity layers in one Pratt pass
Orders at steps two and three imply every pair except immediate neighbors
is already sorted. A single neighbor comparator can no longer spoil any
ordered pair in its chain (not just the distant ones).
-/
namespace Shellsort
variable {n h : ℕ} {α : Type*} [LinearOrder α]

def WideOrdered (h : ℕ) (A : Fin n → α) : Prop :=
  ∀ i j, i.val+2*h ≤ j.val → i.val ≡ j.val [MOD h] → A i ≤ A j

theorem wide_of_two_three (hp : 0<h) {A : Fin n → α} (h₂ : GapOrdered (2*h) A)
    (h₃ : GapOrdered (3*h) A) : WideOrdered h A := by
  intro i j hle hm
  have hle' : i.val≤j.val := by omega
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' hle').1 hm
  have hadd : j.val=i.val+h*d := by omega
  have hd₂ : 2≤d := by
    by_contra! h'; interval_cases d <;> simp_all
  have hstep (z : Fin n) (v : ℕ) (hh : j.val=z.val+v*(2*h)) : A z≤A j := by
    have H := h₂.steps z v (hh ▸ j.isLt)
    exact (show (⟨z.val+v*(2*h),hh ▸ j.isLt⟩:Fin n)=j from Fin.ext hh.symm) ▸ H
  by_cases ev : d%2=0
  · apply hstep i (d/2); have hh : d=2*(d/2) := by omega
    nth_rw 1 [hadd,hh]; ring
  · let v := (d-3)/2
    have hd' : d=3+2*v := by dsimp [v]; omega
    have H : i.val+3*h ≤ j.val := by rw [hadd,hd']; nlinarith
    let l : Fin n := ⟨i.val+3*h,H.trans_lt j.isLt⟩
    exact (h₃ i l rfl).trans (hstep l v (by change j.val=i.val+3*h+v*(2*h); rw [hadd,hd']; ring))

private theorem gate_preserves_pair (e : Gate n h) (hp : 0<h) {A : Fin n → α}
    (hw : WideOrdered h A) {i j : Fin n} (hij : i.val<j.val)
    (hm : i.val ≡ j.val [MOD h]) (hor : A i≤A j) : e.run A i ≤ e.run A j := by
  by_cases hb : A e.hi < A e.lo
  · simp only [Gate.run,hb,↓reduceIte,Gate.exchanged,Function.comp_apply]
    have hdist := Nat.le_of_dvd (show 0<j.val-i.val by omega) ((Nat.modEq_iff_dvd' hij.le).1 hm)
    have hs := e.step
    have base : e.lo.val ≡ e.hi.val [MOD h] := by rw [hs]; change e.lo.val%h=(e.lo.val+h)%h; simp
    by_cases hi : i=e.lo
    · subst i; rw [Equiv.swap_apply_left]
      by_cases hj : j=e.hi
      · subst j; rw [Equiv.swap_apply_right]; exact hb.le
      · rw [Equiv.swap_apply_of_ne_of_ne (show j≠e.lo by intro H; subst j; omega) hj]; exact hb.le.trans hor
    by_cases hi' : i=e.hi
    · subst i; rw [Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne (show j≠e.lo by intro H; subst j; omega) (by intro H; subst j; omega)]
      exact hw _ _ (by omega) (base.trans hm)
    rw [Equiv.swap_apply_of_ne_of_ne hi hi']
    by_cases hj : j=e.lo
    · subst j; rw [Equiv.swap_apply_left]; exact hw _ _ (by omega) (hm.trans base)
    by_cases hj' : j=e.hi
    · subst j; rw [Equiv.swap_apply_right]; exact hor.trans hb.le
    · rwa [Equiv.swap_apply_of_ne_of_ne hj hj']
  · simpa [Gate.run,hb] using hor

private theorem Gate.wide (e : Gate n h) (hp : 0<h) {A : Fin n → α} (hw : WideOrdered h A) :
    WideOrdered h (e.run A) := fun i j hle hm => gate_preserves_pair e hp hw (by omega) hm (hw _ _ hle hm)

private theorem gates_wide (es : List (Gate n h)) (hp : 0<h) {A : Fin n → α} (hw : WideOrdered h A) :
    WideOrdered h (Pass.evalGates es A) := by
  induction es generalizing A with
  | nil => exact hw
  | cons e es ih => exact ih (e.wide hp hw)

private theorem gates_pair (es : List (Gate n h)) (hp : 0<h) {A : Fin n → α}
    (hw : WideOrdered h A) {i j : Fin n} (hij : i.val<j.val) (hm : i.val ≡ j.val [MOD h])
    (hor : A i≤A j) : Pass.evalGates es A i ≤ Pass.evalGates es A j := by
  induction es generalizing A with
  | nil => exact hor
  | cons e es ih => exact ih (e.wide hp hw) (gate_preserves_pair e hp hw hij hm hor)

theorem Pass.evalGates_append (u v : List (Gate n h)) (A : Fin n → α) :
    Pass.evalGates (u++v) A=Pass.evalGates v (Pass.evalGates u A) := by
  induction u generalizing A with
  | nil => rfl
  | cons e u ih => exact ih _

/-- One fixed scan in any order works; in particular the two disjoint
parity layers work if together they visit all adjacent pairs. -/
theorem scans_sort_wide (es : List (Gate n h)) (hp : 0<h)
    (hcov : ∀ i j : Fin n, j.val=i.val+h → ∃ e∈es, e.lo=i ∧ e.hi=j) {A : Fin n → α}
    (hw : WideOrdered h A) : GapOrdered h (Pass.evalGates es A) := by
  intro i j he
  obtain ⟨e,hE,rfl,rfl⟩ := hcov i j he
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hE
  rw [Pass.evalGates_append]
  change Pass.evalGates v (e.run (Pass.evalGates u A)) e.lo ≤ Pass.evalGates v (e.run (Pass.evalGates u A)) e.hi
  apply gates_pair v hp (e.wide hp (gates_wide u hp hw)) (by omega)
  · rw [he]; change e.lo.val%h=(e.lo.val+h)%h; simp
  · let B := Pass.evalGates u A
    change e.run B e.lo ≤ e.run B e.hi
    by_cases hh : B e.hi < B e.lo
    · simpa [Gate.run,hh,Gate.exchanged] using hh.le
    · simpa [Gate.run,hh] using (not_lt.1 hh)

end Shellsort
