module
public import Patience.OrdersBinaryPrepared

/-! # A counted binary implementation of floors of logarithms
Long division by the fixed base consumes at least one significant input
bit at every nonterminal call. The returned natural is built by binary
addition, not by a unit-cost counter of unbounded size. -/
@[expose] public section
namespace Patience.Orders.Binary
open Query

def logCost (w : ℕ) := D w+(17*w+1)+14*w

def logRun (w b : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,_ => (0,0)
  | s+1,n =>
    let qr := pairAddress w n b
    let test := conditional w 0 qr.1.1
    if test.1.2 then (0,qr.2+test.2) else
      let t := logRun w b s qr.1.1
      let v := plus w t.1 1
      (v.1,qr.2+test.2+t.2+v.2)

theorem logRun_spec (w b s n : ℕ) (hw : 0<w) (hb : 2≤b) (hbw : b<2^w) (hs : s≤w) (hn : n<2^s) :
    (logRun w b s n).1=Nat.log b n ∧ (logRun w b s n).2≤s*logCost w ∧ Nat.log b n≤s := by
  induction s generalizing n with
  | zero =>
    have hn0 : n=0 := by simpa using hn
    simp [logRun,hn0]
  | succ s ih =>
    have hh := hn.trans_le (Nat.pow_le_pow_right (by decide) hs)
    have hD := pairAddress_spec hh (show 0<b by omega) hbw
    have hq := (Nat.div_le_self n b).trans_lt hh
    have ht := conditional_spec (show 0<2^w by positivity) hq
    have hq' : n/b<2^s := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr
      rw [pow_succ] at hn
      exact hn.trans_le (Nat.mul_le_mul_left _ hb)
    obtain ⟨hv,hc,hlog⟩ := ih (n/b) (by omega) hq'
    have hslt : s+1<2^w := hs.trans_lt (Nat.lt_pow_self (by decide : 1<2))
    have hsmall : Nat.log b (n/b)+1<2^w := by omega
    have step : logRun w b (s+1) n = (if n/b=0 then (0,D w+(17*w+1)) else
        (Nat.log b (n/b)+1,D w+(17*w+1)+(logRun w b s (n/b)).2+14*w)) := by
      dsimp only [logRun]; rw [hD,ht]
      by_cases z : n/b=0
      · simp only [z,le_refl,decide_true,ite_true]; rfl
      · have nn : ¬ n/b ≤ 0 := fun h => z (Nat.eq_zero_of_le_zero h)
        simp only [nn,decide_false,Bool.false_eq_true,ite_false,z,hv,plus_spec hsmall]
        rfl
    rw [step]
    by_cases hnb : n<b
    · have hz := Nat.div_eq_of_lt hnb
      rw [ite_eq_left hz,Nat.log_of_lt hnb]
      have hp : D w+(17*w+1)≤logCost w := by unfold logCost; omega
      exact ⟨rfl,hp.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos s)),Nat.zero_le _⟩
    · have hn' : b≤n := by omega
      have hqb : n/b≠0 := (Nat.div_pos hn' (by omega)).ne'
      rw [ite_eq_right hqb,Nat.log_of_one_lt_of_le (by omega : 1<b) hn']
      refine ⟨rfl,?_,by omega⟩
      change D w+(17*w+1)+(logRun w b s (n/b)).2+14*w ≤ (s+1)*logCost w
      rw [Nat.succ_mul s (logCost w)]
      have heq : D w+(17*w+1)+(logRun w b s (n/b)).2+14*w = (logRun w b s (n/b)).2+logCost w := by unfold logCost; omega
      rw [heq]; exact Nat.add_le_add_right hc _

end Patience.Orders.Binary
