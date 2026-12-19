module

public import WienerOrientations.Excess
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! Directed walks, simple shortest paths and directed cycles (§§1, 3 and 5). -/
namespace WienerOrientations

open Finset
noncomputable section
variable {V : Type*} {D : Digraph V} {x y z : V} {n m : ℕ}

/-- Only positions 0,…,n of the trace are used. -/
def trace (D : Digraph V) (a : ℕ → V) (n : ℕ) : Prop :=
  ∀ i, i < n → D.Adj (a i) (a (i+1))

def acyclic (D : Digraph V) : Prop := ∀ x n, ¬reachesIn D x x (n+1)

theorem reaches_concat (h : reachesIn D x y n) (k : reachesIn D y z m) :
    reachesIn D x z (n+m) := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    rwa [h, zero_add]
  | succ n ih =>
    obtain ⟨v, hv, hw⟩ := h
    rw [Nat.succ_add]
    exact ⟨v, hv, ih hw⟩

theorem trace.slice {a : ℕ → V} (h : trace D a n) (i k : ℕ) (hi : i+k ≤ n) :
    reachesIn D (a i) (a (i+k)) k := by
  induction k generalizing i with
  | zero => exact rfl
  | succ k ih =>
    rw [show i+k.succ = (i+1)+k by omega]
    exact ⟨_, h i (by omega), ih _ (by omega)⟩

private theorem trace.shorten {a : ℕ → V} (h : trace D a n)
    {i j : ℕ} (hi : i < j) (hj : j ≤ n) (he : a i = a j) :
    reachesIn D (a 0) (a n) (i + (n-j)) := by
  have a₁ := h.slice 0 i (by omega)
  have a₂ := h.slice j (n-j) (by omega)
  rw [zero_add, he] at a₁
  rw [Nat.add_sub_cancel' hj] at a₂
  exact reaches_concat a₁ a₂

theorem reaches_iff_trace : reachesIn D x y n ↔
    ∃ a : ℕ → V, a 0 = x ∧ a n = y ∧ trace D a n := by
  constructor
  · induction n generalizing x with
    | zero => exact fun h => ⟨fun _ => x, rfl, h, by intro i hi; omega⟩
    | succ n ih =>
      rintro ⟨z,a,r⟩
      obtain ⟨f,hf,hg,tr⟩ := ih r
      let b : ℕ → V := fun i => match i with
        | 0 => x
        | i+1 => f i
      refine ⟨b,rfl,hg,?_⟩
      intro i hi
      cases i with
      | zero => exact show D.Adj x (f 0) from hf.symm ▸ a
      | succ i => exact tr i (by omega)
  · rintro ⟨a, rfl, rfl, tr⟩
    simpa using tr.slice 0 n (by omega)

theorem distance_attained (h : ∃ n, reachesIn D x y n) :
    reachesIn D x y (distance D x y) := by
  exact Nat.sInf_mem (s := {n | reachesIn D x y n}) h

theorem simple_shortest (h : ∃ n, reachesIn D x y n) :
    ∃ a : ℕ → V, a 0 = x ∧ a (distance D x y) = y ∧ trace D a (distance D x y) ∧
      Set.InjOn a (Set.Iic (distance D x y)) := by
  obtain ⟨a,h₀,hn,tr⟩ := reaches_iff_trace.mp (distance_attained h)
  refine ⟨a,h₀,hn,tr,?_⟩
  have inj : ∀ i j, i < j → j ≤ distance D x y → a i ≠ a j := by
    intro i j hi hj he
    have short := tr.shorten hi hj he
    rw [h₀, hn] at short
    have : distance D x y ≤ i + (distance D x y - j) :=
      Nat.sInf_le (s := {k | reachesIn D x y k}) short
    omega
  intro i hi j hj he
  rcases lt_trichotomy i j with l|e|g
  · exact (inj i j l hj he).elim
  · exact e
  · exact (inj j i g hi he.symm).elim

theorem acyclic_iff : acyclic D ↔ ¬ ∃ (n : ℕ) (a : ℕ → V),
    0 < n ∧ a 0 = a n ∧ trace D a n ∧ Set.InjOn a (Set.Iio n) := by
  constructor
  · rintro hd ⟨n,a,hn,eq,tr,_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hd (a 0) k (reaches_iff_trace.mpr ⟨a,rfl,eq.symm,tr⟩)
  · intro no x n r
    let P : Set ℕ := {k | 0 < k ∧ reachesIn D x x k}
    have hP : P.Nonempty := ⟨n+1, Nat.succ_pos _, r⟩
    obtain ⟨hp,wr⟩ := show 0 < sInf P ∧ reachesIn D x x (sInf P) from Nat.sInf_mem hP
    obtain ⟨a,h₀,hn,tr⟩ := reaches_iff_trace.mp wr
    apply no
    refine ⟨_,a,hp,h₀.trans hn.symm,tr,?_⟩
    have inj : ∀ i j, i < j → j < sInf P → a i ≠ a j := by
      intro i j hi hj he
      have short := tr.shorten hi hj.le he
      rw [h₀, hn] at short
      have : sInf P ≤ i + (sInf P - j) := Nat.sInf_le (s := P) ⟨by omega, short⟩
      omega
    intro i hi j hj he
    rcases lt_trichotomy i j with l|e|g
    · exact (inj i j l hj he).elim
    · exact e
    · exact (inj j i g hi he.symm).elim

theorem distance_lt_card [Fintype V] (D : Digraph V) (x y : V) :
    distance D x y < Fintype.card V := by
  by_cases h : ∃ n, reachesIn D x y n
  · obtain ⟨a,_,_,_,ha⟩ := simple_shortest h
    have hcard := Fintype.card_le_of_injective (fun i : Fin (distance D x y + 1) => a i.val)
      (fun i j he => Fin.ext (ha (show i.val ≤ distance D x y by omega)
        (show j.val ≤ distance D x y by omega) he))
    rwa [Fintype.card_fin] at hcard
  · rw [distance_eq_zero_iff.mpr (.inr h)]
    exact Fintype.card_pos_iff.mpr ⟨x⟩

theorem distance_le_interior (D : Digraph V) (s : Finset V)
    (h : ∀ a b c, D.Adj a b → D.Adj b c → b ∈ s) (x y : V) :
    distance D x y ≤ s.card + 1 := by
  by_cases r : ∃ n, reachesIn D x y n
  · obtain ⟨a,_,_,tr,ha⟩ := simple_shortest r
    have bound : (Ioo 0 (distance D x y)).card ≤ s.card := by
      apply card_le_card_of_injOn a
      · intro i hi
        obtain ⟨ip,ie⟩ := mem_Ioo.mp hi
        have b := tr (i-1) (by omega)
        rw [Nat.sub_add_cancel ip] at b
        exact h _ _ _ b (tr i ie)
      · exact ha.mono (fun i hi => (mem_Ioo.mp hi).2.le)
    rw [Nat.card_Ioo] at bound
    omega
  · rw [distance_eq_zero_iff.mpr (.inr r)]
    exact Nat.zero_le _

end
end WienerOrientations
