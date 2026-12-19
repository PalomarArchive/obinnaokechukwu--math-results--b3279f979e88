module

public import Shellsort.PositiveGaps
public import Shellsort.Comparator

@[expose] public section

/-! # Fixed complete-pass networks and their resource bounds
Per-pass completeness is required only on reachable prefixes. A layer has a
list of fixed gates and the concatenated endpoint list is duplicate-free;
it therefore contains at most floor(n/2) comparators.
-/

open Finset
namespace Shellsort

structure Layer (n h : ℕ) where
  gates : List (Gate n h)
  disjoint : (gates.flatMap fun e => [e.lo,e.hi]).Nodup

theorem Layer.capacity {n h : ℕ} (L : Layer n h) : 2*L.gates.length ≤ n := by
  have hh := L.disjoint.length_le_card
  simpa [List.length_flatMap, Nat.mul_comm] using hh

structure Pass (n : ℕ) where
  gap : ℕ
  pos : 0 < gap
  lt_size : gap < n
  layers : List (Layer n gap)

namespace Pass
variable {n h : ℕ} {α : Type*} [LinearOrder α]

def gates (P : Pass n) := P.layers.flatMap Layer.gates
def size (P : Pass n) := P.gates.length
def depth (P : Pass n) := P.layers.length

def evalGates : List (Gate n h) → (Fin n → α) → (Fin n → α)
  | [], A => A
  | e::es, A => evalGates es (e.run A)

def eval (P : Pass n) (A : Fin n → α) := evalGates P.gates A

theorem evalGates_ordered (es : List (Gate n h)) {A : Fin n → α} (ho : GapOrdered h A) :
    evalGates es A = A := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [evalGates,e.run_ordered ho,ih]

theorem eval_ordered (P : Pass n) {A : Fin n → α} (ho : GapOrdered P.gap A) :
    P.eval A = A := evalGates_ordered _ ho

theorem gates_cover_inversions (es : List (Gate n h)) (hp : 0<h) (A : Fin n → α) :
    invCount h A ≤ invCount h (evalGates es A)+es.length := by
  induction es generalizing A with
  | nil => simp [evalGates]
  | cons e es ih =>
    have hh := e.count_le_after_add_one hp A
    have ht := ih (e.run A)
    simp only [evalGates,List.length_cons]; omega

theorem size_le_layers (P : Pass n) : 2*P.size ≤ n*P.depth := by
  have aux (ls : List (Layer n P.gap)) : 2*(ls.flatMap Layer.gates).length ≤ n*ls.length := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
      linarith [l.capacity]
  exact aux P.layers
end Pass

namespace Network
variable {n : ℕ} {α : Type*} [LinearOrder α]
abbrev gaps (P : List (Pass n)) := P.map Pass.gap
def passAt (P : List (Pass n)) (j : Fin (gaps P).length) : Pass n :=
  P.get ⟨j.val,by simpa using j.isLt⟩
@[simp] theorem gap_passAt (P : List (Pass n)) (j : Fin (gaps P).length) :
    (passAt P j).gap = (gaps P).get j := by simp [passAt,gaps,List.get_eq_getElem]

def run : List (Pass n) → (Fin n → α) → (Fin n → α)
  | [], A => A
  | p::ps,A => run ps (p.eval A)

theorem run_of_ordered (P : List (Pass n)) {A : Fin n → α} (ha : ∀ p ∈ P, GapOrdered p.gap A) :
    run P A = A := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    rw [run,p.eval_ordered (ha _ List.mem_cons_self)]
    exact ih (fun x hx => ha _ (List.mem_cons_of_mem _ hx))

/-- Finite comparator correctness on reached arrays, for a fixed ambient key type. -/
def CompleteOn (P : List (Pass n)) (α : Type*) [LinearOrder α] : Prop :=
  ∀ (A : Fin n → α) (j : Fin (gaps P).length),
    GapOrdered (passAt P j).gap ((passAt P j).eval (run (P.take j.val) A))

def Orders (P : List (Pass n)) (b : ℕ) (α : Type*) [LinearOrder α] : Prop :=
  ∀ A : Fin n → α, GapOrdered b (run P A)

/-- Minimal assumptions needed by the lower proof: only initial permutations,
not arbitrary tied arrays. Intermediate pass correctness remains reachable-only. -/
def CompletePerm (P : List (Pass n)) : Prop :=
  ∀ (A : Equiv.Perm (Fin n)) (j : Fin (gaps P).length),
    GapOrdered (passAt P j).gap ((passAt P j).eval (run (P.take j.val) A))

def OrdersPerm (P : List (Pass n)) (b : ℕ) : Prop :=
  ∀ A : Equiv.Perm (Fin n), GapOrdered b (run P A)

def size (P : List (Pass n)) : ℕ := ∑ j, (passAt P j).size
def depth (P : List (Pass n)) : ℕ := ∑ j, (passAt P j).depth

theorem valid_gaps (P : List (Pass n)) (h : ℕ) (hh : h ∈ gaps P) : 0<h ∧ h<n := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.1 hh; exact ⟨p.pos,p.lt_size⟩

theorem pass_resource_perm (P : List (Pass n)) (hc : CompletePerm P) (j : Fin (gaps P).length) :
    charge n (gaps P) j ≤ (passAt P j).size := by
  let p := passAt P j
  obtain ⟨A,ha,hw⟩ := worst_attained n ((gaps P).take j.val) ((gaps P).get j)
  have hprev : ∀ pp ∈ P.take j.val, GapOrdered pp.gap A := by
    intro pp hpp; apply ha; simpa [gaps,List.map_take] using List.mem_map_of_mem (f := Pass.gap) hpp
  have H := hc A j; rw [run_of_ordered _ hprev] at H
  have hz := invCount_ordered H
  have hh := Pass.gates_cover_inversions p.gates p.pos (A : Fin n → Fin n)
  change invCount p.gap A ≤ invCount p.gap (p.eval A)+p.size at hh
  change invCount p.gap (p.eval A)=0 at hz
  rw [hz,zero_add] at hh
  change worst n _ _ ≤ _; rw [hw]; simpa [p] using hh

theorem pass_resource (P : List (Pass n)) (hc : CompleteOn P (Fin n)) (j : Fin (gaps P).length) :
    charge n (gaps P) j ≤ (passAt P j).size := pass_resource_perm P (fun A => hc A) j

/-- Both resources in (2), in their equivalent integer forms; plus the stronger
layer-capacity inequality used in the small-ratio part of Theorem 1. -/
theorem resources_perm (P : List (Pass n)) (hc : CompletePerm P) :
    (∑ j, charge n (gaps P) j) ≤ size P ∧ 2*size P ≤ n*depth P ∧
      2*(∑ j, charge n (gaps P) j) ≤ n*depth P := by
  have hS : (∑ j, charge n (gaps P) j) ≤ size P := sum_le_sum fun j _ => pass_resource_perm P hc j
  have hD : 2*size P ≤ n*depth P := by
    simp only [size,depth,mul_sum]
    exact sum_le_sum fun j _ => (passAt P j).size_le_layers
  exact ⟨hS,hD,(Nat.mul_le_mul_left 2 hS).trans hD⟩

theorem resources (P : List (Pass n)) (hc : CompleteOn P (Fin n)) :
    (∑ j, charge n (gaps P) j) ≤ size P ∧ 2*size P ≤ n*depth P ∧
      2*(∑ j, charge n (gaps P) j) ≤ n*depth P := resources_perm P (fun A => hc A)

theorem positive_gap_size (P : List (Pass n)) (hc : CompleteOn P (Fin n))
    {g : ℕ} (hg : g ∈ gaps P) (hn : 2*g ≤ n) :
    let p := ((paid n (gaps P)).card:ℝ)
    1 ≤ p ∧ n*p/256*(((n:ℝ)/g)^(1/Real.sqrt p)-Real.exp 1) ≤ size P := by
  apply paid_budget _ hg (valid_gaps P) hn
  exact_mod_cast (resources P hc).1

end Network
end Shellsort
