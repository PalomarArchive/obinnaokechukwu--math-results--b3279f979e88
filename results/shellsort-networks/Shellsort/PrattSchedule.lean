module

public import Shellsort.PrattPass
public import Shellsort.NetworkLower

@[expose] public section

/-! # The scaled Pratt schedule and correctness on reachable inputs
We use all b·2^u·3^v < n in descending order. Whenever doubled or tripled
gaps are not already past the array boundary, they were handled earlier.
-/
open Finset
namespace Shellsort.Pratt
open Network
variable {n b : ℕ}

noncomputable def smooth (n b : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter fun h => ∃ u v : ℕ, h=b*2^u*3^v
theorem mem_smooth {h : ℕ} : h∈smooth n b ↔ h<n ∧ ∃ u v : ℕ, h=b*2^u*3^v := by
  classical
  simp [smooth]
noncomputable def order (n b : ℕ) := (smooth n b).sort (·≥·)
theorem valid {h : ℕ} (hb : 0<b) (hh : h∈order n b) : 0<h ∧ h<n := by
  obtain ⟨hn,⟨u,v,rfl⟩⟩ := mem_smooth.1 ((mem_sort _).1 hh); exact ⟨by positivity,hn⟩

noncomputable def schedule (n b : ℕ) (hb : 0<b) : List (Pass n) :=
  (order n b).attach.map fun h => pass n h.val (valid hb h.property).1 (valid hb h.property).2

theorem gap_list (hb : 0<b) : gaps (schedule n b hb) = order n b := by
  simp [schedule,Network.gaps,List.map_map,Function.comp_def]

theorem earlier_or_large (hb : 0<b) (j : Fin (gaps (schedule n b hb)).length) (v : ℕ) (hv : v=2 ∨ v=3) :
    n≤v*(passAt (schedule n b hb) j).gap ∨
    v*(passAt (schedule n b hb) j).gap∈(gaps (schedule n b hb)).take j.val := by
  classical
  let P := schedule n b hb
  let H := gaps P
  let h := H.get j
  rw [gap_passAt]; change n≤v*h ∨ v*h ∈ H.take j.val
  by_cases he : n≤v*h; · exact Or.inl he
  right
  have hH : H=order n b := gap_list _
  have hh : h ∈ order n b := hH ▸ List.get_mem H j
  obtain ⟨_,u,w,hform⟩ := mem_smooth.1 ((mem_sort _).1 hh)
  have hnew : v*h∈H := by
    rw [hH]; apply (mem_sort _).2; apply mem_smooth.2
    refine ⟨Nat.lt_of_not_ge he,?_⟩
    rcases hv with rfl|rfl
    · exact ⟨u+1,w,by rw [hform,pow_succ]; ring⟩
    · exact ⟨u,w+1,by rw [hform,pow_succ]; ring⟩
  obtain ⟨k,hk⟩ := List.mem_iff_get.1 hnew
  have hd : H.Pairwise (·≥·) := by rw [hH]; exact pairwise_sort _ _
  have hhp := (valid hb hh).1
  have hlt : k<j := by
    have hv' : 1<v := by rcases hv with rfl|rfl <;> decide
    have Hlt : h<v*h := by nlinarith
    rcases lt_trichotomy k j with hh|hEq|hGt
    · exact hh
    · subst k; change h=v*h at hk; omega
    · have Hge := hd.rel_get_of_lt hGt
      change h≥H.get k at Hge; omega
  have hk' : k.val < (H.take j.val).length := by simp; exact hlt
  have hm := List.getElem_mem (l := H.take j.val) hk'
  rw [List.getElem_take] at hm; exact hk ▸ hm

private theorem run_append {α : Type*} [LinearOrder α] (P Q : List (Pass n)) (A : Fin n → α) :
    run (P++Q) A = run Q (run P A) := by
  induction P generalizing A with
  | nil => rfl
  | cons p ps ih => exact ih _

private theorem run_step {α : Type*} [LinearOrder α] (P : List (Pass n)) (A : Fin n → α)
    (j : Fin (gaps P).length) :
    run (P.take (j.val+1)) A = (passAt P j).eval (run (P.take j.val) A) := by
  have hj : j.val < P.length := by simpa using j.isLt
  rw [List.take_succ_eq_append_getElem hj, run_append]; rfl

private theorem pass_valid_for_input {α : Type*} [LinearOrder α] (hb : 0<b)
    (p : Pass n) (hp : p∈schedule n b hb) (A : Fin n → α)
    (h₂ : GapOrdered (2*p.gap) A) (h₃ : GapOrdered (3*p.gap) A) :
    GapOrdered p.gap (p.eval A) := by
  obtain ⟨h,_,rfl⟩ := List.mem_map.1 hp
  exact pass_sorts _ _ h₂ h₃

private theorem prefix_orders {α : Type*} [LinearOrder α] (hb : 0<b) (A : Fin n → α)
    (k : ℕ) (hkn : k≤(schedule n b hb).length) :
    ∀ h∈(gaps (schedule n b hb)).take k, GapOrdered h (run ((schedule n b hb).take k) A) := by
  let P := schedule n b hb
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : k<P.length := hkn
    let j : Fin (gaps P).length := ⟨k,by simpa using hk⟩
    let p := passAt P j
    let B := run (P.take k) A
    have IH : ∀ h∈(gaps P).take k, GapOrdered h B := ih hk.le
    have ready (v : ℕ) (hv : v=2 ∨ v=3) : GapOrdered (v*p.gap) B := by
      rcases earlier_or_large hb j v hv with H|H
      · intro x y he; have := y.isLt; change n≤v*p.gap at H; omega
      · exact IH _ H
    have hp : p∈P := List.get_mem _ _
    have hsorted := pass_valid_for_input hb p hp B (ready 2 (Or.inl rfl)) (ready 3 (Or.inr rfl))
    intro h hh
    have H := run_step P A j
    change run (P.take (k+1)) A = p.eval B at H
    change GapOrdered h (run (P.take (k+1)) A); rw [H]
    change h∈(gaps P).take (k+1) at hh
    rw [List.take_succ_eq_append_getElem j.isLt,List.mem_append] at hh
    rcases hh with hold|hnew
    · exact preserves_gap_order (p.chainReorders B) hsorted (IH h hold)
    · have : h=p.gap := by simpa [p,gap_passAt] using hnew
      simpa only [this] using hsorted

/-- The single concrete decreasing schedule has complete passes on every
reachable input and produces b-order, simultaneously for all allowed key types. -/
theorem schedule_correct {α : Type*} [LinearOrder α] (hb : 0<b) (hbn : b<n) :
    CompleteOn (schedule n b hb) α ∧ Orders (schedule n b hb) b α := by
  let P := schedule n b hb
  constructor
  · intro A j
    have hk : j.val<P.length := by simpa using j.isLt
    have hm : (passAt P j).gap ∈ (gaps P).take (j.val+1) := by
      rw [gap_passAt,List.take_succ_eq_append_getElem j.isLt]; apply List.mem_append_right; exact List.mem_singleton.mpr rfl
    have H := prefix_orders hb A (j.val+1) hk _ hm
    rwa [run_step P A j] at H
  · intro A
    have hm : b ∈ gaps P := by
      rw [show gaps P = order n b from gap_list _]
      apply (mem_sort _).2; apply mem_smooth.2; exact ⟨hbn,0,0,by simp⟩
    have hmem : b∈(gaps P).take P.length := by rwa [(List.take_eq_self_iff _).mpr (by simp [gaps])]
    have H := prefix_orders hb A P.length le_rfl b hmem
    simpa [P] using H

end Shellsort.Pratt
