module
public import Patience.PrimitiveLastRankUniform
/-! # Summing the final-group losses over all small primes
The integer 4 is explicitly left out of the telescoping bound. The
large-alphabet remainder is added once per eligible prime. -/
open Matrix Finset
open scoped Matrix BigOperators
namespace Patience.Primitive.LastRank
open FiniteLaw
@[expose] public def primesTo (m : ℕ) := (Icc 1 m).filter Nat.Prime
@[expose] public noncomputable def rate (p : ℕ) : ℝ := 1/((p:ℝ)*(p-1))
public theorem rate_nn (p : ℕ) : 0≤rate p := by cases p <;> simp [rate]; positivity

private theorem all_rate (k : ℕ) : ∑ j ∈ range (k+2),rate j=1-1/((k+1:ℕ):ℝ) := by
  induction k with
  | zero => norm_num [rate,sum_range_succ]
  | succ k ih =>
    rw [show k+1+2=k+2+1 by omega,sum_range_succ,ih]
    simp only [rate,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    have h1 : 0<(k:ℝ)+1 := by positivity
    have h2 : 0<(k:ℝ)+2 := by positivity
    rw [show (k:ℝ)+2-1=k+1 by ring,show (k:ℝ)+1+1=k+2 by ring]
    field_simp; ring

public theorem sum_prime_rate (m : ℕ) : ∑ p ∈ primesTo m,rate p ≤ 11/12 := by
  have h4 : 4∉primesTo m := fun hm => (by decide : ¬Nat.Prime 4) (mem_filter.mp hm).2
  have hsub : insert 4 (primesTo m) ⊆ range (m+6) := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_range.mpr (by omega)
    · have := (mem_Icc.mp (mem_filter.mp hx).1).2; exact mem_range.mpr (by omega)
  have h := sum_le_sum_of_subset_of_nonneg (f:=rate) hsub (fun i _ _ => rate_nn i)
  rw [sum_insert h4,show m+6=(m+4)+2 by omega,all_rate] at h
  have z : rate 4=1/12 := by norm_num [rate]
  rw [z] at h
  linarith [show 0≤1/(((m+4+1:ℕ):ℝ)) by positivity]

/-- On the original array with independent integer draws, for each
prime test only the prefixes that have reached codimension exactly 64. -/
public theorem small_primes_last {h : ℕ} (hh : 0<h) {α : Type} [Fintype α]
    (P : Matrix (Fin h) α ℤ) :
    let H := h^20
    let law := independent (fun _ : Fin 65 => independent (fun _ : Fin h => uniformFin H (Nat.pow_pos hh)))
    law.prob (fun x => ∃ p ∈ primesTo (h^6),
      let A := P.map (Int.castRingHom (ZMod p))
      h-A.rank=64 ∧
        (fromCols A (Matrix.of fun i j => ((x j i).val:ZMod p))).rank<h) ≤ 11/12+65/(h:ℝ)^7 := by
  classical
  intro H law
  let m := h^6
  let T (p : ℕ) (x : Fin 65 → Fin h → Fin H) := let A := P.map (Int.castRingHom (ZMod p))
    h-A.rank=64 ∧ (fromCols A (Matrix.of fun i j => ((x j i).val:ZMod p))).rank<h
  have test (p : ℕ) (hp : p∈primesTo m) :
      law.prob (T p) ≤ rate p+(h:ℝ)*65*m/H := by
    have prime := (mem_filter.mp hp).2
    have : Fact p.Prime := ⟨prime⟩
    have hpm := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hpH : p≤H := hpm.trans (Nat.pow_le_pow_right hh (by decide : 6≤20))
    let A := P.map (Int.castRingHom (ZMod p))
    by_cases hr : h-A.rank=64
    · have eq : law.prob (T p) = law.prob (fun x => (append A (fun j i => ((x j i).val:ZMod p))).rank<h) :=
        prob_congr law (fun _ => ⟨And.right,fun H => ⟨hr,H⟩⟩)
      rw [eq]
      have hw := wide_bad (L:=64) (Nat.pow_pos hh) hpH A hr
      have hc : (h:ℝ)*65*p/H ≤ (h:ℝ)*65*m/H := by gcongr
      exact hw.trans (add_le_add (geom_rate prime.two_le) (by norm_num only [Nat.cast_ofNat,Nat.reduceAdd,show (64:ℝ)+1=65 by norm_num]; exact hc))
    · have eq : law.prob (T p)=0 := by
        unfold FiniteLaw.prob; apply sum_eq_zero; intro x _
        exact ite_eq_right fun hx => hr hx.1
      rw [eq]; exact add_nonneg (rate_nn p) (by positivity)
  have hu := union_bound law (primesTo m) T (fun x => ∃ p∈primesTo m,T p x) (fun _ hx => hx)
  refine hu.trans ((sum_le_sum test).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hc : (primesTo m).card≤m := (card_filter_le ..).trans (by simp)
  have hhr : 0<(h:ℝ) := by exact_mod_cast hh
  apply add_le_add (sum_prime_rate m)
  calc _ ≤ (m:ℝ)*((h:ℝ)*65*m/H) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
       _ = 65/(h:ℝ)^7 := by dsimp only [H,m]; push_cast; field_simp
end Patience.Primitive.LastRank
