module
public import Patience.ButsonLocalReduceZero
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Exact pushforward along every prime-power reduction (Lemma A.2) -/

@[expose] public section
namespace Patience.Sharp
open Finset
noncomputable section

/-- Decomposition of the new highest digit and the remaining digits. -/
def localDigitEquiv (p l : ℕ) : Fin (p^1) × Fin (p^l) ≃ Fin (p^(l+1)) :=
  finProdFinEquiv.trans (finCongr (by rw [← pow_add,Nat.add_comm]))

private theorem localDigitLift_assoc {p : ℕ} (hp : p.Prime) (m l : ℕ)
    (b : ZMod (p^m)) (u : Fin (p^l)) (v : Fin (p^1)) :
    localLift p (m+l) 1 (localLift p m l b u) v =
      localLift p m (l+1) b (localDigitEquiv p l (v,u)) := by
  unfold localLift
  rw [show ((↑(b.val + p^m * u.val) : ZMod (p^(m+l))).val) = b.val + p^m*u.val
    from localLift_val hp m l b u]
  congr 1
  change b.val+p^m*u.val+p^(m+l)*v.val=b.val+p^m*(u.val+p^l*v.val)
  rw [pow_add]
  ring

/-- Drappeau–Shao Appendix Lemma A.2 for every actual prime-power fiber
(including the bottom modulus one). The exact canonical representatives
are b.val + (p^m)u modulo p^(m+l). -/
theorem localSmoothWeight_pushforward {p : ℕ} (hp : p.Prime) (m l : ℕ) (α y : ℝ)
    (b : ZMod (p^m)) :
    (∑ u : Fin (p^l), localSmoothWeight p (m+l) α y (localLift p m l b u)) =
      localSmoothWeight p m α y b := by
  induction l with
  | zero =>
      have h (u : Fin (p^0)) : localLift p m 0 b u = b := by
        let _ : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
        have hu : u.val=0 := by
          have hh : u.val<1 := by simpa using u.isLt
          omega
        simp [localLift,hu]
      simp_rw [h]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,pow_zero,Nat.cast_one,nsmul_eq_mul,one_mul,Nat.add_zero]
  | succ l ih =>
      let f := fun u : Fin (p^(l+1)) =>
        localSmoothWeight p (m+(l+1)) α y (localLift p m (l+1) b u)
      change (∑ u, f u) = _
      rw [← (localDigitEquiv p l).sum_comp f,Fintype.sum_prod_type,Finset.sum_comm]
      simp only [f, ← localDigitLift_assoc hp m l b]
      calc
        _ = ∑ u : Fin (p^l), localSmoothWeight p (m+l) α y (localLift p m l b u) := by
          apply sum_congr rfl
          intro u _
          exact localPushforward_step hp (m+l) α y (localLift p m l b u)
        _ = _ := ih

/-- The actual quotient ring hom used to push weights forward. -/
def localReduction (p m l : ℕ) : ZMod (p^(m+l)) →+* ZMod (p^m) :=
  ZMod.castHom (show p^m ∣ p^(m+l) by rw [pow_add]; exact dvd_mul_right _ _) (ZMod (p^m))

private theorem finEquiv_val {n : ℕ} [NeZero n] (a : Fin n) :
    (ZMod.finEquiv n a).val = a.val := by
  cases n with
  | zero => exact a.elim0
  | succ n => rfl

/-- The complete radix enumeration of the upstairs residues. -/
def localRadixEquiv (p m l : ℕ) (hp : p.Prime) :
    Fin (p^l) × ZMod (p^m) ≃ ZMod (p^(m+l)) := by
  letI : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI : NeZero (p^(m+l)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv _).toEquiv.symm).trans
    (finProdFinEquiv.trans ((finCongr (by rw [pow_add,Nat.mul_comm])).trans (ZMod.finEquiv _).toEquiv))

theorem localRadixEquiv_apply {p : ℕ} (hp : p.Prime) (m l : ℕ)
    (u : Fin (p^l)) (b : ZMod (p^m)) :
    localRadixEquiv p m l hp (u,b)=localLift p m l b u := by
  let _ : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p^(m+l)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : ((ZMod.finEquiv (p^m)).symm b).val=b.val := by
    rw [← finEquiv_val ((ZMod.finEquiv (p^m)).symm b), RingEquiv.apply_symm_apply]
  have hl : (localRadixEquiv p m l hp (u,b)).val=b.val+p^m*u.val := by
    unfold localRadixEquiv
    simp only [Equiv.trans_apply,Equiv.prodCongr_apply]
    change (ZMod.finEquiv _ _).val = _
    rw [finEquiv_val]
    change ((ZMod.finEquiv (p^m)).symm b).val+p^m*u.val=b.val+p^m*u.val
    rw [hv]
  rw [← ZMod.natCast_zmod_val (localRadixEquiv p m l hp (u,b)),hl]
  rfl

/-- Pushforward in the test-function form needed before a conductor split;
the sum on the left runs over all actual upstairs residues. -/
theorem localSmoothWeight_pushforward_sum {p : ℕ} (hp : p.Prime) (m l : ℕ)
    (α y : ℝ) (f : ZMod (p^m) → ℂ) [NeZero (p^m)] [NeZero (p^(m+l))] :
    (∑ a : ZMod (p^(m+l)), (localSmoothWeight p (m+l) α y a : ℂ) *
      f (localReduction p m l a)) =
      ∑ b : ZMod (p^m), (localSmoothWeight p m α y b : ℂ) * f b := by
  rw [← (localRadixEquiv p m l hp).sum_comp _,Fintype.sum_prod_type]
  simp only [localRadixEquiv_apply hp]
  simp only [localReduction,localLift_reduce p m l hp]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← Finset.sum_mul,← Complex.ofReal_sum,localSmoothWeight_pushforward hp]

end
end Patience.Sharp
