module

public import Shellsort.Network

@[expose] public section

/-! # The four-key example (§6)
Every statement below is checked by the kernel, without native_decide.
The exhaustive table covers all 4⁴ arrays for the upper bounds; permutation
witnesses attain all three separate maxima and the joint maximum.
-/
namespace Shellsort.FourKeys
open Finset
abbrev Key := Fin 4
abbrev Arr := Key → Key

private def score (h : ℕ) (A : Arr) : ℕ := ∑ i : Key, ∑ j : Key,
  if i.val<j.val ∧ h∣(j.val-i.val) ∧ A j<A i then 1 else 0

private theorem score_spec (h : ℕ) (A : Arr) : invCount h A=score h A := by
  classical
  simp only [invCount,invPairs,card_filter,Fintype.sum_prod_type,score]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  by_cases hh : i.val<j.val ∧ h∣(j.val-i.val) ∧ A j<A i <;> simp [hh]

def g03 : Gate 4 3 := ⟨0,3,rfl⟩
def g02 : Gate 4 2 := ⟨0,2,rfl⟩
def g13 : Gate 4 2 := ⟨1,3,rfl⟩
def g01 : Gate 4 1 := ⟨0,1,rfl⟩
def g12 : Gate 4 1 := ⟨1,2,rfl⟩
def g23 : Gate 4 1 := ⟨2,3,rfl⟩
def thirdGates := [g01,g12,g23,g01,g12,g01]
def after3 (A : Arr) := g03.run A
def after2 (A : Arr) := g13.run (g02.run (after3 A))
def exchangeCount {h : ℕ} : List (Gate 4 h) → Arr → ℕ
  | [], _ => 0
  | e::es,A => (if A e.hi < A e.lo then 1 else 0)+exchangeCount es (e.run A)
def joint (A : Arr) := exchangeCount [g03] A + exchangeCount [g02,g13] (after3 A) +
  exchangeCount thirdGates (after2 A)

def a2413 : Arr := ![1,3,0,2]
def a2143 : Arr := ![1,0,3,2]
def a3412 : Arr := ![2,3,0,1]
def a1324 : Arr := ![0,2,1,3]
def id4 : Arr := ![0,1,2,3]

private def checkedOrder (h : ℕ) (A : Arr) : Prop := ∀ i j : Key, j.val=i.val+h → A i≤A j
private instance (h : ℕ) (A : Arr) : Decidable (checkedOrder h A) := by unfold checkedOrder; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem table : ∀ A : Arr,
    score 3 A≤1 ∧ (checkedOrder 3 A → score 2 A≤2) ∧
    (checkedOrder 3 A → checkedOrder 2 A → score 1 A≤2) ∧
    checkedOrder 3 (after3 A) ∧ checkedOrder 2 (after2 A) ∧
    checkedOrder 1 (Pass.evalGates thirdGates (after2 A)) ∧ joint A≤4 := by decide +kernel

private theorem permutation_of (A : Arr) (ha : Function.Bijective A) :
    ∃ a : Equiv.Perm Key, (a : Arr)=A := ⟨Equiv.ofBijective A ha,rfl⟩

/-- The paper's maxima, with the exact same W definition as Theorem 2. -/
theorem separate_maxima : worst 4 [] 3=1 ∧ worst 4 [3] 2=2 ∧ worst 4 [3,2] 1=2 := by
  have up3 : worst 4 [] 3≤1 := by
    obtain ⟨A,_,h⟩ := worst_attained 4 [] 3; rw [h,score_spec]; exact (table A).1
  have up2 : worst 4 [3] 2≤2 := by
    obtain ⟨A,ha,h⟩ := worst_attained 4 [3] 2; rw [h,score_spec]; exact (table A).2.1 (ha 3 (by simp))
  have up1 : worst 4 [3,2] 1≤2 := by
    obtain ⟨A,ha,h⟩ := worst_attained 4 [3,2] 1; rw [h,score_spec]
    exact (table A).2.2.1 (ha 3 (by simp)) (ha 2 (by simp))
  obtain ⟨p,hp⟩ := permutation_of a3412 (by decide +kernel)
  obtain ⟨q,hq⟩ := permutation_of a2413 (by decide +kernel)
  obtain ⟨r,hr⟩ := permutation_of a2143 (by decide +kernel)
  have l₃ := invCount_le_worst [] 3 p (by simp)
  have l₂ := invCount_le_worst [3] 2 q (by
    intro h hh; simp at hh; subst h; rw [hq]; exact (by decide +kernel : checkedOrder 3 a2413))
  have l₁ := invCount_le_worst [3,2] 1 r (by
    intro h hh; simp at hh; rcases hh with rfl|rfl <;> rw [hr]
    · exact (by decide +kernel : checkedOrder 3 a2143)
    · exact (by decide +kernel : checkedOrder 2 a2143))
  rw [score_spec,hp,show score 3 a3412=1 by decide +kernel] at l₃
  rw [score_spec,hq,show score 2 a2413=2 by decide +kernel] at l₂
  rw [score_spec,hr,show score 1 a2143=2 by decide +kernel] at l₁
  exact ⟨le_antisymm up3 l₃,le_antisymm up2 l₂,le_antisymm up1 l₁⟩

/-- No permutation incurs five exchanges; 3412 incurs four. After its three
passes the displayed states are 2413, 1324 and 1234. -/
theorem joint_maximum : (∀ p : Equiv.Perm Key, joint p≤4) ∧
    ∃ p : Equiv.Perm Key, joint p=4 ∧ (p : Arr)=a3412 ∧
      after3 p=a2413 ∧ after2 p=a1324 ∧ Pass.evalGates thirdGates (after2 p)=id4 := by
  refine ⟨fun p => (table p).2.2.2.2.2.2,?_⟩
  obtain ⟨p,hp⟩ := permutation_of a3412 (by decide +kernel)
  refine ⟨p,?_⟩; rw [hp]; decide +kernel

/-- Direct count of all exchanges along any fixed list of chain-neighbor gates. -/
private theorem accounting {h : ℕ} (hp : 0<h) (es : List (Gate 4 h)) (A : Arr) :
    exchangeCount es A + invCount h (Pass.evalGates es A) = invCount h A := by
  induction es generalizing A with
  | nil => simp [exchangeCount,Pass.evalGates]
  | cons e es ih =>
    have H := ih (e.run A)
    by_cases hb : A e.hi < A e.lo
    · have h₁ := e.exact_drop hp A hb
      simp only [exchangeCount,Pass.evalGates,hb,↓reduceIte]; omega
    · have h₁ : e.run A=A := by simp [Gate.run,hb]
      simp only [exchangeCount,Pass.evalGates,hb,↓reduceIte,zero_add,h₁] at H ⊢; exact H

/-- The joint count is exactly the sum of the separate inversion counts on the
three *reached* arrays, rather than the sum of three independent maxima. -/
theorem joint_cost (A : Arr) : joint A =
    invCount 3 A + invCount 2 (after3 A) + invCount 1 (after2 A) := by
  obtain ⟨_,_,_,h₃,h₂,h₁,_⟩ := table A
  have hh₃ := accounting (by decide : 0<3) [g03] A
  have hh₂ := accounting (by decide : 0<2) [g02,g13] (after3 A)
  have hh₁ := accounting (by decide : 0<1) thirdGates (after2 A)
  change _ + invCount 3 (after3 A) = _ at hh₃
  change _ + invCount 2 (after2 A) = _ at hh₂
  rw [invCount_ordered (show GapOrdered 3 (after3 A) from h₃)] at hh₃
  rw [invCount_ordered (show GapOrdered 2 (after2 A) from h₂)] at hh₂
  rw [invCount_ordered (show GapOrdered 1 _ from h₁)] at hh₁
  unfold joint; omega

end Shellsort.FourKeys
