module
public import Patience.UpperFairIntegral
public import Patience.UpperFairGridTransfer

/-! # One actual optimal pair, with both integer totals attaining both costs -/
open Matrix Patience.Tour
open scoped Matrix BigOperators ENNReal
namespace Patience.Fair

public theorem padded_integer_witness {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {q n : ℕ} (hq : 0<q) (S : SplitCore α q) (hfit : Fintype.card α+3≤n) (v : ℝ)
    (hx : v≤∑ i,|S.x i|) (hy : v≤∑ i,|S.y i|) (hxi : ∀ i,S.x i∈integerRing) (hyi : ∀ i,S.y i∈integerRing) :
    ∃ T : SignedWitness (Fin n) q, v≤∑ i,T.left i ∧ v≤∑ i,T.right i ∧
      (∀ i,T.left i∈integerRing) ∧ (∀ i,T.right i∈integerRing) := by
  obtain ⟨ι,f,d,h,U,hux,huy⟩ := integer_filler hq (n-(Fintype.card α+3))
  let C := sumCore S U
  let e : (α ⊕ ι) ⊕ Unit ≃ Fin n := Fintype.equivOfCardEq (by simp [h]; omega)
  let W := splitWitness C hq
  let T := renameWitness e W
  have hl : ∑ i,T.left i=∑ i,W.left i := e.symm.sum_comp W.left
  have hr : ∑ i,T.right i=∑ i,W.right i := e.symm.sum_comp W.right
  refine ⟨T,?_,?_,?_,?_⟩
  · rw [hl]; simp only [W,splitWitness_left,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Finset.univ_unique,Finset.sum_singleton,abs_one,C,sumCore,Sum.elim_inl,Sum.elim_inr]
    linarith only [hx,Finset.sum_nonneg (fun i (_ : i∈Finset.univ) => abs_nonneg (U.x i))]
  · rw [hr]; simp only [W,splitWitness_right,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Finset.univ_unique,Finset.sum_singleton,abs_one,C,sumCore,Sum.elim_inl,Sum.elim_inr]
    linarith only [hy,Finset.sum_nonneg (fun i (_ : i∈Finset.univ) => abs_nonneg (U.y i))]
  · intro i; change W.left (e.symm i)∈integerRing
    rcases e.symm i with (a|u)|j
    · exact integer_abs (hxi a)
    · exact integer_abs (hux u)
    · simp [W]
  · intro i; change W.right (e.symm i)∈integerRing
    rcases e.symm i with (a|u)|j
    · exact integer_abs (hyi a)
    · exact integer_abs (huy u)
    · simp [W]

public theorem actual_integer_witness {r q n : ℕ} (hr : 4≤r) (hav : Orders.Available r)
    (hq : 0<q) (hfit : r^2+3≤n) :
    ∃ W : SignedWitness (Fin n) q,
      ((q:ℝ)*r)^(r*(r-1)/2-1)≤∑ i,W.left i ∧ ((q:ℝ)*r)^(r*(r-1)/2-1)≤∑ i,W.right i ∧
      (∀ i,W.left i∈integerRing) ∧ (∀ i,W.right i∈integerRing) := by
  cases r with
  | zero => omega
  | succ k =>
    obtain ⟨H,hg,hc,_,hs⟩ := hav.real_table
    have hlen : 2≤length k := by
      rw [length_eq]; exact (by omega : 2≤k).trans (Nat.le_mul_of_pos_left k (Nat.succ_pos k))
    let l : Fin (length k) := ⟨length k/2-1,by omega⟩
    let j : Fin (length k) := ⟨length k/2,by omega⟩
    have hadj : l.val+1=j.val := by dsimp [l,j]; omega
    let S := middleCore H hg hc hs (by omega : 2≤k) hq l j hadj
    let b := (q:ℝ)*((k+1:ℕ):ℝ)
    have hb : 1≤b := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) (by exact_mod_cast Nat.succ_pos k)
    obtain ⟨hx,hy⟩ := middle_mass H hg hc hs (by omega : 2≤k) hq l j hadj
    obtain ⟨hxi,hyi⟩ := middle_integral H hg hc hs (by omega : 2≤k) hq l j hadj
    have hc' : Fintype.card (Point k)+3≤n := by simpa [Point,pow_two] using hfit
    have he := padded_integer_witness hq S hc' (b^(length k/2-1)) hx
      ((pow_le_pow_right₀ hb (by dsimp [j]; omega : length k/2-1≤length k-1-j.val)).trans hy) hxi hyi
    simpa only [Nat.add_one_sub_one,←length_eq] using he

/-- Existential statement about the same game: both strategies are strictly
positive and individually unique against unrestricted behavioral opponents.
Each attains its integer total in both patience and roundedness. -/
public theorem fair_lower_example {r q n : ℕ} [NeZero n] (hr : 4≤r) (hav : Orders.Available r)
    (hq : 0<q) (hfit : r^2+3≤n) :
    ∃ (G : Game (Fin n) (Fin n)) (x y : Fin n→ℝ) (L R : ℤ),
      TransitionGrid q G ∧ (q=1 → deterministic G) ∧ IsMixed x ∧ IsMixed y ∧
      (∀ i,0<x i) ∧ (∀ j,0<y j) ∧
      (∀ p (hp : IsMixed p),RowHalf G p hp ↔ p=x) ∧
      (∀ p (hp : IsMixed p),ColHalf G p hp ↔ p=y) ∧
      ((q:ℝ)*r)^(r*(r-1)/2-1)≤(L:ℝ) ∧ ((q:ℝ)*r)^(r*(r-1)/2-1)≤(R:ℝ) ∧
      rankCost x 1=(L:ℝ) ∧ rankCost y 1=(R:ℝ) ∧
      roundedness x=ENNReal.ofReal L ∧ roundedness y=ENNReal.ofReal R := by
  obtain ⟨W,hl,hr',hxi,hyi⟩ := actual_integer_witness hr hav hq hfit
  obtain ⟨L,hL⟩ := integerRing.sum_mem (fun i (_ : i∈Finset.univ) => hxi i)
  obtain ⟨R,hR⟩ := integerRing.sum_mem (fun i (_ : i∈Finset.univ) => hyi i)
  have hL' : (L:ℝ)=∑ i,W.left i := hL
  have hR' : (R:ℝ)=∑ i,W.right i := hR
  obtain ⟨hul,hur⟩ := witness_unique hq W
  obtain ⟨hpl,hrl⟩ := integral_unit_costs W.left W.lpos hxi W.lunit
  obtain ⟨hpr,hrr⟩ := integral_unit_costs W.right W.rpos hyi W.runit
  let G := signedGame W.M q hq W.bounded
  have hG : TransitionGrid q G := signed_grid _ _ _ _
  refine ⟨G,normalizeMass W.left,normalizeMass W.right,L,R,hG,fun h => deterministic_of_grid_one _ (h ▸ hG),
    normalizeMass_isMixed _ W.lpos,normalizeMass_isMixed _ W.rpos,normalizeMass_pos _ W.lpos,normalizeMass_pos _ W.rpos,hul,hur,?_⟩
  rw [hL',hR']; exact ⟨hl,hr',hpl,hpr,hrl,hrr⟩
end Patience.Fair
