module
public import Patience.OrdersBinaryInitial

/-! # Compute the largest candidate level directly from input length
For a binary cap of length ell, the routine computes ell^(A+1), takes its
base-nine floor logarithm with verified long division, and increments it.
No real logarithm or unit-cost exponentiation is used in this program. -/
@[expose] public section
namespace Patience.Orders.Binary

def initWidth (A ell : ℕ) := ell*(A+1)+5
def buildLevels (A ell : ℕ) : ℕ × ℕ :=
  let w := initWidth A ell
  let p := powW w ell (A+1)
  let l := logRun w 9 w p.1
  let z := plus w l.1 1
  (z.1,p.2+l.2+z.2)

def levelBudget (A ell : ℕ) :=
  let w := initWidth A ell
  (A+1)*(w*(15*w))+w*logCost w+14*w

theorem buildLevels_spec (A ell : ℕ) (hp : 0<ell) :
    (buildLevels A ell).1=Nat.log 9 (ell^(A+1))+1 ∧ (buildLevels A ell).2≤levelBudget A ell := by
  let w := initWidth A ell
  have hw5 : 5≤w := by unfold w initWidth; omega
  have h9 : 9<2^w := lt_of_lt_of_le (by decide : 9<2^5) (Nat.pow_le_pow_right (by decide) hw5)
  have hlen : ell≤ell*(A+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h0 : ell<2^w := (Nat.lt_pow_self (by decide : 1<2)).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold w initWidth; omega))
  have h1 : ell^(A+1)<2^w := by
    have hle := Nat.pow_le_pow_left (Nat.lt_pow_self (n:=ell) (by decide : 1<2)).le (A+1)
    rw [←pow_mul] at hle
    exact hle.trans_lt (Nat.pow_lt_pow_right (by decide) (show ell*(A+1)<w by unfold w initWidth; omega))
  obtain ⟨hl,hc,hh⟩ := logRun_spec w 9 w (ell^(A+1)) (by omega) (by decide) h9 (le_refl _) h1
  have h2 : Nat.log 9 (ell^(A+1))+1<2^w := by
    have hpow : w+1<2^w := by
      have aux : ∀ n : ℕ, 2≤n → n+1<2^n := by
        intro n; induction n with
        | zero => omega
        | succ n ih => intro hn; rcases Nat.eq_or_lt_of_le (show 1≤n by omega) with he|he
                       · subst n; decide
                       · rw [pow_succ]; have := ih (by omega); omega
      exact aux w (by omega)
    omega
  simp only [buildLevels,←show w=initWidth A ell from rfl,powW_spec _ _ _ hp h0 h1,hl,plus_spec h2,true_and]
  exact Nat.add_le_add_right (Nat.add_le_add_left hc _) _

def orderFromBits (A R ell : ℕ) : List Query.Factor × ℕ :=
  let l := buildLevels A ell
  let r := readyRecipe l.1 R
  (r.1,l.2+r.2)

theorem orderFromBits_spec (A R : ℕ) (hR : 0<R) :
    let ell := inputLength R
    let L := lastLevel A R+1
    (orderFromBits A R ell).1=Query.recipe A R ∧
      (orderFromBits A R ell).2≤levelBudget A ell+recipeBudget L R := by
  intro ell L
  obtain ⟨hl,hb⟩ := buildLevels_spec A ell (Nat.succ_pos _)
  change (buildLevels A ell).1=L at hl
  obtain ⟨hr,hc⟩ := readyRecipe_spec A R hR
  change (readyRecipe L R).1=Query.recipe A R at hr
  simp only [orderFromBits,hl,hr,true_and]
  exact Nat.add_le_add hb hc

end Patience.Orders.Binary
