module
public import Patience.ButsonMinorPointCharacterEuler
public import Patience.ButsonMajorPerronDirichlet

/-! # Absolute Dirichlet convergence of the finite twisted product

Harper, arXiv:1208.5992, Proposition 1 proof (p. 11) and §3.3 (p. 16).
The summation uses the genuine positive y-friable integers.
-/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem smoothCharacterEuler_term_mul {m : ℕ}
    (χ : DirichletCharacter ℂ m) {u v : ℕ} (hu : 0<u) (hv : 0<v) (z : ℂ) :
    χ ((u*v:ℕ):ZMod m)*smoothPerronGeo (u*v) z =
      (χ (u:ZMod m)*smoothPerronGeo u z)*(χ (v:ZMod m)*smoothPerronGeo v z) := by
  unfold smoothPerronGeo
  rw [Nat.cast_mul,map_mul,Nat.cast_mul,log_mul (by exact_mod_cast hu.ne') (by exact_mod_cast hv.ne'),
    Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

/-- L(s,χ;y) is the convergent twisted Dirichlet series on Re(s)>0. -/
theorem hasSum_smoothCharacterEuler (y : ℝ) {m : ℕ}
    (χ : DirichletCharacter ℂ m) {z : ℂ} (hz : 0<z.re) :
    HasSum (fun n : Nat.factoredNumbers (saddlePrimes y) =>
      χ (n.val:ZMod m)*smoothPerronGeo n.val z) (smoothCharacterEuler y χ z) := by
  let f (n : ℕ) := if n=0 then 0 else χ (n:ZMod m)*smoothPerronGeo n z
  have hf₁ : f 1=1 := by simp [f,smoothPerronGeo,map_one]
  have hmul {u v : ℕ} (_h : u.Coprime v) : f (u*v)=f u*f v := by
    by_cases hu : u=0
    · simp [hu,f]
    by_cases hv : v=0
    · simp [hv,f]
    simp only [f,ite_eq_right hu,ite_eq_right hv,ite_eq_right (mul_ne_zero hu hv)]
    exact smoothCharacterEuler_term_mul χ (Nat.pos_of_ne_zero hu) (Nat.pos_of_ne_zero hv) z
  have hgeo {p : ℕ} (hp : p.Prime) (n : ℕ) :
      f (p^n)=(χ (p:ZMod m)*smoothPerronGeo p z)^n := by
    induction n with
    | zero => simp [hf₁]
    | succ n ih =>
      rw [pow_succ]
      simp only [f,ite_eq_right (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hp.ne_zero)]
      rw [smoothCharacterEuler_term_mul χ (Nat.pow_pos hp.pos) hp.pos]
      simp only [f,ite_eq_right (pow_ne_zero _ hp.ne_zero)] at ih
      rw [ih,pow_succ]
  have hnorm {p : ℕ} (hp : p.Prime) :
      ‖χ (p:ZMod m)*smoothPerronGeo p z‖<1 :=
    calc
      _ ≤ ‖smoothPerronGeo p z‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
      _ < 1 := smoothPerronGeo_norm_lt_one hp hz
  have hsumm {p : ℕ} (hp : p.Prime) : Summable (fun n : ℕ => ‖f (p^n)‖) := by
    simpa only [hgeo hp,norm_pow] using
      summable_geometric_of_lt_one (norm_nonneg _) (hnorm hp)
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf₁ @hmul @hsumm (saddlePrimes y)).2
  have hfilter : (saddlePrimes y).filter Nat.Prime = saddlePrimes y :=
    Finset.filter_true_of_mem (fun p hp => (mem_saddlePrimes.mp hp).1)
  rw [hfilter] at h
  have hprod : (∏ p ∈ saddlePrimes y, ∑' n : ℕ, f (p^n)) = smoothCharacterEuler y χ z := by
    unfold smoothCharacterEuler
    apply Finset.prod_congr rfl
    intro p hp
    have hpr := (mem_saddlePrimes.mp hp).1
    simp only [hgeo hpr]
    exact tsum_geometric_of_norm_lt_one (hnorm hpr)
  rw [hprod] at h
  convert h using 1
  ext n
  simp only [f,ite_eq_right (Nat.mem_factoredNumbers.mp n.property).1]

end
end Patience.Sharp
