module

public import AdderBounds.BinaryReduction
public import AdderBounds.Parity
public import AdderBounds.Conditioning
import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # The residual estimate for every fixed revealed set -/

noncomputable section
open Real Finset
namespace AdderBounds.Residual
open Spin
variable {n : ℕ}
abbrev Bits (n : ℕ) := Word n Letter
def mask (S : Finset (Fin n)) (x : Bits n) : Bits n := fun j => if j ∈ S then x j else 0
variable (P Q : Law (Bits n)) (S : Finset (Fin n))
def rem (P : Law (Bits n)) (S : Finset (Fin n)) := P.entropy-(P.push (mask S)).entropy
def step (P : Law (Bits n)) (S : Finset (Fin n)) (i : Fin n) := rem P S - rem P (insert i S)

theorem mask_eq {x y : Bits n} : mask S x = mask S y ↔ ∀ j ∈ S, x j = y j := by
  constructor
  · intro h j hj
    simpa only [mask,ite_eq_left hj] using congrFun h j
  · intro h; funext j
    by_cases hj : j ∈ S
    · simp [mask,hj,h j hj]
    · simp [mask,hj]

theorem step_avg (i : Fin n) : step P S i =
    P.mean (fun x => ((P.given (mask S) x).push (fun z => z i)).entropy) := by
  let f (z : Bits n) := (mask S z,z i)
  let g := mask (insert i S)
  have e : (P.push g).entropy = (P.push f).entropy := by
    apply le_antisymm
    · let T (z : Bits n × Letter) (j : Fin n) := if j = i then z.2 else z.1 j
      have eq : (fun z => T (f z)) = g := by
        funext z j; by_cases h : j = i <;> simp [T,f,g,mask,h]
      have he := (P.push f).push_entropy T
      rwa [Law.push_comp,eq] at he
    · have eq : (fun z => f (g z)) = f := by
        funext z
        change (mask S (g z),g z i) = (mask S z,z i)
        refine Prod.ext ((mask_eq S).mpr ?_) (by simp [g,mask])
        intro j hj
        have hj' : j ∈ insert i S := mem_insert_of_mem hj
        simp [g, mask, hj']
      have he := (P.push g).push_entropy f
      rwa [Law.push_comp,eq] at he
  rw [Law.chain_given,step,rem,rem]
  unfold f g at e
  rw [e]; ring

theorem entropy_mem (B : Law Letter) : B.entropy ∈ Set.Icc (0:ℝ) 1 := by
  have h := E_range (spin_mem B)
  rw [← bits B] at h
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  exact ⟨(mul_nonneg_iff_of_pos_right hp).mp h.1,
    (mul_le_mul_iff_left₀ hp).mp (by rw [one_mul];exact h.2)⟩

theorem step_mem (i : Fin n) : step P S i ∈ Set.Icc (0:ℝ) 1 := by
  rw [step_avg]
  have h (x : Bits n) := entropy_mem ((P.given (mask S) x).push (fun z => z i))
  exact ⟨(P.const 0).symm.le.trans (P.le fun x => (h x).1),
    (P.le fun x => (h x).2).trans (P.const 1).le⟩

theorem step_zero {i : Fin n} (hi : i ∈ S) : step P S i = 0 := by simp [step,hi]

private theorem map_product {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (X : Law A) (Y : Law B) (f : A → C) (g : B → D) :
    (X.prod Y).push (fun x => (f x.1,g x.2)) = (X.push f).prod (Y.push g) := by
  ext ⟨c,d⟩
  simp only [Law.push,Law.prod,Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ha : f a = c <;> by_cases hb : g b=d <;> simp [ha,hb]

theorem letters (f : Letter → Letter → Fin 3) (hi : Set.InjOn (letterMap f) (P.support Q)) :
    P.entropy+Q.entropy ≤ ∑ i, out (P.push (fun x => x i)) (Q.push (fun y => y i)) f := by
  have h : Set.InjOn (letterMap f) {z | (P.prod Q).p z ≠ 0} := by
    refine hi.mono ?_
    intro z hz
    change P.p z.1 * Q.p z.2 ≠ 0 at hz
    exact ⟨left_ne_zero_of_mul hz,right_ne_zero_of_mul hz⟩
  rw [←Law.entropy_prod,←Law.support_entropy _ _ h]
  refine (Law.subadditive _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  rw [out,←map_product,Law.push_comp,Law.push_comp]; rfl

theorem pair (hi : Set.InjOn (letterMap plus) (P.support Q)) :
    P.entropy + Q.entropy ≤ ∑ i, ((P.push (fun x => x i)).entropy +
    (Q.push (fun y => y i)).entropy - (P.push (fun x => x i)).entropy*(Q.push (fun y => y i)).entropy/2) := by
  have h := add_le_add (letters P Q _ hi) (letters P Q _ (flip_inj P Q hi))
  have e := sum_le_sum (s:=univ) fun i _ => parity (P.push (fun x => x i)) (Q.push (fun y => y i))
  rw [←sum_div,sum_add_distrib] at e
  linarith only [h,e]

theorem mean_support {A : Type} [Fintype A] (D : Law A) {f g : A → ℝ}
    (h : ∀ a, D.p a ≠ 0 → f a ≤ g a) : D.mean f ≤ D.mean g := by
  refine sum_le_sum fun a _ => ?_
  by_cases ha : D.p a = 0
  · simp [ha]
  exact mul_le_mul_of_nonneg_left (h a ha) (D.nonneg a)

theorem residual (hi : Set.InjOn (letterMap plus) (P.support Q)) :
    rem P S + rem Q S ≤ ∑ i, (step P S i + step Q S i - step P S i*step Q S i/2) := by
  have sub (x : Bits n) (hx : P.p x ≠ 0) (y : Bits n) (hy : Q.p y ≠ 0) :
      (P.given (mask S) x).support (Q.given (mask S) y) ⊆ P.support Q := by
    intro z hz
    exact ⟨(P.given_support _ hx hz.1).2,(Q.given_support _ hy hz.2).2⟩
  have e := mean_support P fun x hx => mean_support Q fun y hy => pair _ _ (hi.mono (sub x hx y hy))
  simpa only [Law.mean_sum,Law.add,Law.sub,Law.div,Law.smul,Law.mul,Law.const,Law.remaining,
    rem,step_avg] using e
end AdderBounds.Residual
