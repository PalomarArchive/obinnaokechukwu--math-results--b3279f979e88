module
public import Patience.PrimitiveLastRankNormal
import Mathlib.Algebra.Ring.GeomSum
/-! # Uniform final-block rank and the exact sum of reciprocal powers -/
open Matrix Finset
open scoped Matrix BigOperators
namespace Patience.Primitive.LastRank
open FiniteLaw
open Classical in
/-- A finite incidence union bound retains the known witness multiplicity. -/
public theorem witness_mass {a i : Type} [Fintype a] [Fintype i] (μ : FiniteLaw a)
    (Bad : a → Prop) (T : i → a → Prop) (k : ℕ)
    (hc : ∀ x,Bad x → k≤(univ.filter (fun j => T j x)).card) :
    (k:ℝ)*μ.prob Bad ≤ ∑ j, μ.prob (T j) := by
  classical
  unfold prob; rw [mul_sum,sum_comm]
  apply sum_le_sum; intro x _
  have eq : (∑ j,if T j x then μ.weight x else 0)=
      ((univ.filter fun j => T j x).card:ℝ)*μ.weight x := by
    calc _ = ∑ j ∈ univ.filter (fun j => T j x),μ.weight x := by
           rw [sum_filter]
         _ = _ := by simp
  rw [eq]; by_cases hx : Bad x
  · rw [ite_eq_left hx]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc x hx) (μ.nonneg x)
  · rw [ite_eq_right hx,mul_zero]; positivity [μ.nonneg x]

/-- The exact count of possible normal lines gives the same geometric sum
as revealing the L rows of a uniform L by L+1 matrix in the quotient.
This proof stays in the original ambient space of the fixed prefix. -/
public theorem uniform_bad {p h L : ℕ} [Fact p.Prime] {α : Type} [Fintype α]
    (A : Matrix (Fin h) α (ZMod p)) (hc : h-A.rank=L) :
    (independent (fun _ : Fin (L+1) => independent (fun _ : Fin h => fieldLaw p))).prob
      (fun x => (append A x).rank<h) ≤
        (∑ i ∈ range L, (p:ℝ)^i)/((p:ℝ)^(L+1)) := by
  classical
  let μ := independent (fun _ : Fin h => fieldLaw p)
  let ν := independent (fun _ : Fin (L+1) => μ)
  let T (w : Normals A) (x : Fin (L+1) → Fin h → ZMod p) := ∀ j,w.val.val ⬝ᵥ x j=0
  have hz (w : Normals A) : w.val.val≠0 := fun h => w.property (Subtype.ext h)
  have hw (w : Normals A) : ν.prob (T w)≤ ((p:ℝ)⁻¹)^(L+1) := by
    rw [show ν.prob (T w)=_ from independent_rectangle (fun _ : Fin (L+1) => μ)
      (fun _ z => w.val.val ⬝ᵥ z=0)]
    calc _ ≤ ∏ _j : Fin (L+1), (p:ℝ)⁻¹ := by
           apply prod_le_prod₀
           · intro j _; exact sum_nonneg fun x _ => by split <;> simp [μ.nonneg]
           · exact fun _ _ => pivot_atom w.val.val (hz w) _ _ (by positivity) (fun _ => le_rfl) 0
         _ = _ := by simp
  have hh := witness_mass ν (fun x => (append A x).rank<h) T (p-1) (fun x hx => by
    have hn := bad_witness_count A x hx
    apply hn.trans; apply Finset.card_le_card; intro w hw
    simp only [mem_filter,mem_univ,true_and,T] at hw ⊢; exact hw)
  have hb := (sum_le_sum (s:=univ) (fun w _ => hw w))
  simp only [sum_const,card_univ,nsmul_eq_mul,normal_card,hc] at hb
  have hp : 1<p := Nat.Prime.one_lt Fact.out
  have hp' : 1<(p:ℝ) := by exact_mod_cast hp
  have hp0 : 0<(p:ℝ) := by linarith
  have hl : (1:ℕ)≤p^L := Nat.one_le_pow _ _ (by omega)
  have hs := hh.trans hb
  rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_one,Nat.cast_sub hl,Nat.cast_one,Nat.cast_pow,inv_pow] at hs
  have hg := geom_sum_mul (p:ℝ) L
  apply (le_of_mul_le_mul_left ?_ (show 0<(p:ℝ)-1 by linarith) : ν.prob _ ≤ _)
  calc _ ≤ ((p:ℝ)^L-1)*((p:ℝ)^(L+1))⁻¹ := hs
       _ = _ := by rw [←hg]; ring

/-- Finite geometric sum relaxation, retaining the telescoping prime budget. -/
public theorem geom_rate {p L : ℕ} (hp : 2≤p) :
    (∑ i ∈ range L,(p:ℝ)^i)/((p:ℝ)^(L+1)) ≤ 1/((p:ℝ)*(p-1)) := by
  have h1 : 1<(p:ℝ) := by exact_mod_cast (show 1<p by omega)
  have h0 : 0<(p:ℝ) := by linarith
  have hg := geom_sum_mul (p:ℝ) L
  rw [div_le_div_iff₀ (by positivity) (mul_pos h0 (by linarith)),one_mul,pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_right (by linarith : (∑ i ∈ range L,(p:ℝ)^i)*((p:ℝ)-1)≤(p:ℝ)^L) h0.le]

public theorem wide_bad {p h L H : ℕ} [Fact p.Prime] {α : Type} [Fintype α]
    (hh : 0<H) (hpH : p≤H) (A : Matrix (Fin h) α (ZMod p)) (hc : h-A.rank=L) :
    (independent (fun _ : Fin (L+1) => independent (fun _ : Fin h => uniformFin H hh))).prob
      (fun x => (append A (fun j i => ((x j i).val:ZMod p))).rank<h) ≤
      (∑ i ∈ range L,(p:ℝ)^i)/((p:ℝ)^(L+1))+(h:ℝ)*(L+1)*p/H := by
  have hf := block_coupling (h:=h) (f:=L+1) hh hpH (fun x => (append A x).rank<h)
  simpa only [Nat.cast_add,Nat.cast_one] using hf.trans (add_le_add_left (uniform_bad A hc) _)
end Patience.Primitive.LastRank
