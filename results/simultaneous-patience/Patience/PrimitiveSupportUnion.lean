module
public import Patience.PrimitiveFullWitness

/-! # Simultaneous support bound over all primes, with no prior bound on the modulus -/

namespace Patience.Primitive
open Matrix FiniteLaw

/-- Unordered k-element subsets of an n-element coordinate set. -/
public abbrev Choices (n k : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard k)

private theorem choice_card {n k : ℕ} (S : Choices n k) : S.val.card = k :=
  (Finset.mem_powersetCard.mp S.property).2

/-- Finite union estimate in the source, keeping the two binomial factors and the
number of potential extra witness columns exactly rather than hiding them in polynomial
slack. Moduli range over *all* primes inside the same failure event. -/
public theorem simultaneous_support_union {h n g : ℕ} (hh : 42 ≤ h) (hn : 0 < n) (hg : g ≤ h)
    (base sign : Fin n → Fin h → ℤ) (hsgn : ∀ j i, sign j i = 1 ∨ sign j i = -1)
    (hb : ∀ j i (b : Bool), |((base j i + if b then sign j i else 0 : ℤ):ℝ)| ≤ Real.exp (20*(h:ℝ)))
    (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/2) :
    (independent (fun _ : Fin n => bits (Fin h) u hu.le (by linarith))).prob
      (fun x => ∃ (p : ℕ) (_ : p.Prime) (v : Fin h → ZMod p), v ≠ 0 ∧
        v ᵥ* (sparseMatrix base sign x).map (Int.castRingHom (ZMod p)) = 0 ∧
        (rowSupport v).card ≤ g) ≤
      ∑ t : Fin g, (h.choose (t.val+1):ℝ)*(n.choose t.val:ℝ)*n*(h^3+1:ℕ)*
        (Real.exp (-min (((t.val+1:ℕ):ℝ)*u) 1/8))^(n-(t.val+1)) := by
  classical
  let I := fun t : Fin g => Choices h (t.val+1) × Choices n t.val × Fin n
  let μ := independent (fun _ : Fin n => bits (Fin h) u hu.le (by linarith))
  let F := fun (w : Sigma I) (x : Fin n → Fin h → Bool) =>
    certEvent (sparseMatrix base sign x) (indices w.2.1 (choice_card w.2.1))
      (indices w.2.2.1 (choice_card w.2.2.1)) w.2.2.2
  let M := fun t : Fin g => (h^3+1:ℕ)*Real.exp (-min (((t.val+1:ℕ):ℝ)*u) 1/8)^(n-(t.val+1))
  have one (w : Sigma I) : μ.prob (F w) ≤ M w.1 :=
    full_fixed_sparse_probability hh (by have := w.1.isLt; omega) _ _ _ base sign hsgn hb u hu hu'
  refine (union_bound μ (Finset.univ : Finset (Sigma I)) F _ ?_).trans ?_
  · intro x hx
    obtain ⟨p,hp,v,hv,hker,hcard⟩ := hx
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨t,R,hr,J,hj,k,ht,hcert⟩ := exists_sparse_certificate hn _ v hv hker hcard
    let wt : Fin g := ⟨t,by omega⟩
    let wr : Choices h (t+1) := ⟨R,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hr⟩⟩
    let wj : Choices n t := ⟨J,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hj⟩⟩
    exact ⟨⟨wt,wr,wj,k⟩,Finset.mem_univ _,hcert⟩
  · refine (Finset.sum_le_sum (fun w _ => one w)).trans_eq ?_
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl; intro t _
    simp [I,M,Choices,mul_assoc]

end Patience.Primitive
