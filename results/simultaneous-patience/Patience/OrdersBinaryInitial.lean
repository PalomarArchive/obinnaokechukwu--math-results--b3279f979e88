module
public import Patience.OrdersBinaryLog

/-! # Initial reserve, dyadic multiplier and the complete greedy arithmetic
The cap R is supplied in binary. This module takes its chosen maximum level
as an argument; the later level-limit circuit computes that integer too. -/
@[expose] public section
namespace Patience.Orders.Binary
open Query

def startStock (L R n : ℕ) : (ℕ × ℕ) × ℕ :=
  let w := W L R
  let stock := Positive.run w (reserveCode 0 n)
  let qr := pairAddress w R stock.1
  let log := logRun w 2 w qr.1.1
  let c := powW w 2 log.1
  ((log.1,c.1),stock.2+qr.2+log.2+c.2)

def initBudget (L R : ℕ) :=
  let w := W L R
  L*(2*L+18)*Positive.opPrice w+D w + w*logCost w+w*(w*(15*w))

theorem initialize_spec (L R n : ℕ) (_hR : 0<R) (hn : n≤L) (hf : stock n≤R) :
    let e := Nat.log 2 (R/stock n)
    (startStock L R n).1=(e,2^e) ∧ (startStock L R n).2 ≤ initBudget L R := by
  intro e
  let w := W L R
  obtain ⟨he,hc⟩ := generatedReserve 0 n L R (by omega)
  rw [reserve_zero] at he
  have hwR := capWidth L R
  have hwB := hf.trans_lt hwR
  have hpr := pairAddress_spec hwR (stock_pos n) hwB
  have hq : R/stock n < 2^w := (Nat.div_le_self _ _).trans_lt hwR
  have h4 : 4≤w := by unfold w W; omega
  have h2 : 2<2^w := lt_of_lt_of_le (by decide : 2<2^4) (Nat.pow_le_pow_right (by decide) h4)
  obtain ⟨hl,hlc,hl'⟩ := logRun_spec w 2 w (R/stock n) (by omega) (by decide) h2 (le_refl _) hq
  have hp : R/stock n≠0 := ne_of_gt ((Nat.le_div_iff_mul_le (stock_pos n)).2 (by simpa using hf))
  have hpow := (Nat.pow_log_le_self 2 hp).trans_lt hq
  have hpow' := powW_spec w 2 e (by decide) h2 hpow
  have hsc := hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (2*L+18) hn))
  have hec := Nat.mul_le_mul_right (w*(15*w)) hl'
  change (logRun (W L R) 2 (W L R) (R/stock n)).1=e at hl
  change powW (W L R) 2 e=(2^e,e*((W L R)*(15*W L R))) at hpow'
  simp only [startStock,he,hpr,hl,hpow',true_and]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hsc _) hlc) hec

def readyRecipe (L R : ℕ) :=
  let n := chooseDigit (testStock L R) L
  let e := startStock L R n.1
  let z := getFactors L R n.1 0 e.1.2
  (List.replicate e.1.1 Factor.two ++ z.1,n.2+e.2+z.2)

def recipeBudget (L R : ℕ) := L*stockBudget L R+initBudget L R+L*layerBudget L R

theorem readyRecipe_spec (A R : ℕ) (hR : 0<R) :
    let L := lastLevel A R+1
    (readyRecipe L R).1=recipe A R ∧ (readyRecipe L R).2≤recipeBudget L R := by
  intro L
  let n := depth A R
  have hf := depth_fits hR A
  have hn : n≤L := Nat.findGreatest_le _
  obtain ⟨hn',hc⟩ := plannedDepth_spec A R
  change (chooseDigit (testStock L R) L).1=n at hn'
  change (chooseDigit (testStock L R) L).2≤L*stockBudget L R at hc
  obtain ⟨he,hc'⟩ := initialize_spec L R n hR hn hf
  let exp := Nat.log 2 (R/stock n)
  have hp : R/stock n≠0 := ne_of_gt ((Nat.le_div_iff_mul_le (stock_pos n)).2 (by simpa [n] using hf))
  have hfit : 2^exp*reserve 0 n≤R := by
    rw [reserve_zero]; exact (Nat.le_div_iff_mul_le (stock_pos n)).mp (Nat.pow_log_le_self 2 hp)
  obtain ⟨hl,ht⟩ := getFactors_spec L R n 0 (2^exp) (by positivity) (by simpa using hn) hfit
  change (startStock L R n).1=(exp,2^exp) at he
  simp only [readyRecipe,hn',he,hl,recipe,recipeAt]
  exact ⟨rfl,Nat.add_le_add (Nat.add_le_add hc hc') (ht.trans (Nat.mul_le_mul_right _ hn))⟩

end Patience.Orders.Binary
