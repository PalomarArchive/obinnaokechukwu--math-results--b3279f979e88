module
public import Patience.DigitChainSignal
import Mathlib.Tactic.Linarith
/-! # Row error of the actual delayed binary encoder -/
@[expose] public section
namespace Patience.DigitChain
open Matrix Finset
open scoped Matrix BigOperators

variable {ι : Type*} {L M : ℕ}

def signal (h : M ≤ L) (a : ι → Fin (M+1) → Fin 5) (j : ι) (k : ℕ) (u : Lane) : ℤ :=
  if hk : k<2*L+1 then residual h a (⟨k,hk⟩,u) j else 0

theorem signal_bound (h : M ≤ L) (a : ι → Fin (M+1) → Fin 5) (j : ι) (k : ℕ) (u : Lane) :
    |signal h a j k u| ≤ 1 := by
  unfold signal
  split
  next hk =>
    let l : Fin (2*L+1) := ⟨k,hk⟩
    change |residual h a (l,u) j| ≤ 1
    by_cases ex : ∃ t, l=digitLevel h t
    · obtain ⟨t,et⟩ := ex
      rw [et,residual_at]; simp only [laneBit]; split <;> decide
    · have hn : ∀ t, l≠digitLevel h t := by simpa using ex
      rw [residual_off h a (l,u) j hn]; simp
  next => simp

theorem signal_delayed (h : M ≤ L) (a : ι → Fin (M+1) → Fin 5) (j : ι)
    (k : ℕ) (hk : k < 2*(L-M)) (u : Lane) : signal h a j k u = 0 := by
  have hb : k < 2*L+1 := by omega
  simp only [signal,dite_eq_left hb]
  apply residual_off
  intro t e
  have he := congrArg Fin.val e
  change k=2*(L-t.val) at he
  have := t.isLt
  omega

theorem encoder_response [DecidableEq ι] (h : M ≤ L) (b : ι) (a : ι → Fin (M+1) → Fin 5)
    (i : Idx (2*L+1)) (j : ι) :
    (R (2*L+1) * encoder h b a) i j = (if j=b then (-2:ℤ)^i.1.val else 0) +
      act (signal h a j) i.1.val i.2 := by
  let f := fun k (_ : Lane) => if k=0 then (if j=b then (1:ℤ) else 0) else 0
  have hE (l : Idx (2*L+1)) : encoder h b a l j = f l.1.val l.2 + signal h a j l.1.val l.2 := by
    simp [encoder,f,ite_and,signal,l.1.isLt]
  change (∑ l, row i.1.val i.2 l*encoder h b a l j) = _
  simp_rw [hE]
  rw [act_row (fun k u => f k u+signal h a j k u) _ i.1.isLt,act_add]
  change act (fun k _ => if k=0 then (if j=b then (1:ℤ) else 0) else 0) _ _ + _ = _
  rw [act_spike]; split <;> simp_all

theorem encoder_row_error [DecidableEq ι] [Fintype ι] (h : M ≤ L) (b : ι)
    (a : ι → Fin (M+1) → Fin 5) (hm : 128*Fintype.card ι ≤ 2^(2*(L-M)))
    (i : Idx (2*L+1)) :
    64*(∑ j, |(R (2*L+1) * encoder h b a) i j - (if j=b then (-2:ℤ)^i.1.val else 0)|) ≤
      (2:ℤ)^i.1.val := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨b⟩
  have hB (j : ι) := scaled_delayed_bound (signal h a j) _ (signal_delayed h a j)
    (signal_bound h a j) (Fintype.card ι) hm i.1.val i.2
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hB j)
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at hh
  simp_rw [encoder_response,add_sub_cancel_left]
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast hpos : (0:ℤ)<Fintype.card ι)).mp
  nlinarith only [hh]
end Patience.DigitChain
