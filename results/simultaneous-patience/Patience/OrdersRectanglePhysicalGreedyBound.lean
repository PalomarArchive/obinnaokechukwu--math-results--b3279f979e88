module
public import Patience.OrdersRectanglePhysicalStockBound

/-! # Uniform physical bound for all original greedy recipe layers
The actual reserve recursion is bounded by its checked level majorant.
Every one of the finite digit candidates and accepted exchanges is bounded
before summing the actual layers. No numeric gate surrogate. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePhysicalGreedyBound

open Patience.Orders.Binary

def exchangePolynomial (w L : ℕ) : ℕ :=
  RecipeBaseFactorMachine.price w L+RecipeRaisedFactorMachine.price w L+
  2*(13+RecipePowerMachine.price w 12)+20*w^2+22*w+9+2+14*(w+1)+7

theorem small_power_le (w : ℕ) (m : Fin 13) :
    RecipeExchangeSmallPower.price w m≤13+RecipePowerMachine.price w 12 := by
  have hm : m.val≤12 := by omega
  unfold RecipeExchangeSmallPower.price RecipePowerMachine.price
  gcongr
  omega

theorem exchange_le (w j L : ℕ) (h : j≤L) (m : Fin 13) :
    RecipeGeneratedExchangeReset.price w j m≤exchangePolynomial w L := by
  have e0 : RecipeBaseFactorMachine.price w j≤RecipeBaseFactorMachine.price w L := by
    unfold RecipeBaseFactorMachine.price RecipeWorkspaceTapeMachine.price RecipePowerMachine.price
    gcongr
  have e1 : RecipeRaisedFactorMachine.price w j≤RecipeRaisedFactorMachine.price w L := by
    unfold RecipeRaisedFactorMachine.price RecipeWorkspaceTapeMachine.price RecipePowerMachine.price
    gcongr
  have e2 := small_power_le w m
  have e3 := small_power_le w (RecipeExchangeArithmetic.complement m)
  unfold RecipeGeneratedExchangeReset.price RecipeGeneratedExchange.price RecipeExchangeArithmetic.price exchangePolynomial
  omega

def trialPolynomial (w L : ℕ) : ℕ :=
  13*(exchangePolynomial w L+RecipeGreedyTrialArithmetic.price w+2)

theorem trial_majorant_le (w j L : ℕ) (h : j≤L) :
    RecipeGreedyDigitMachine.trialMajorant w j≤trialPolynomial w L := by
  unfold RecipeGreedyDigitMachine.trialMajorant trialPolynomial
  calc
    _ ≤ ∑ _m : Fin 13, (exchangePolynomial w L+RecipeGreedyTrialArithmetic.price w+2) := by
      apply Finset.sum_le_sum
      intro m _
      have hm := exchange_le w j L h m
      unfold RecipeGeneratedGreedyTrial.price
      omega
    _ = _ := by simp

def layerPolynomial (w L : ℕ) : ℕ :=
  7*w+5+L*RecipeReserveMachine.levelMajorant w L+4*L+8+
  (12*(trialPolynomial w L+2)+1)+exchangePolynomial w L+20*w^2+25*w+12

theorem layer_le (w L j n : ℕ) (h : j+n+1≤L) (m : Fin 13) :
    RecipeGreedyLayerMachine.price w L j n m≤layerPolynomial w L := by
  have hr := RecipeReserveMachine.price_majorant w (j+1) n L (by omega)
  have hn := Nat.mul_le_mul_right (RecipeReserveMachine.levelMajorant w L) (show n≤L by omega)
  have hd := trial_majorant_le w j L (by omega)
  have he := exchange_le w j L (by omega) m
  unfold RecipeGreedyLayerMachine.price RecipeGreedySuffixMachine.price RecipeGreedyDigitMachine.price layerPolynomial
  omega

theorem layer_sum_le (w L j n : ℕ) (h : j+n+1≤L) :
    RecipeGreedyTraceMachine.layerMajorant w L j n≤13*layerPolynomial w L := by
  unfold RecipeGreedyTraceMachine.layerMajorant
  calc
    _ ≤ ∑ _m : Fin 13, layerPolynomial w L := by
      apply Finset.sum_le_sum
      intro m _
      exact layer_le w L j n h m
    _ = _ := by simp

theorem trace_le (w L j n : ℕ) (h : j+n≤L) :
    RecipeGreedyTraceMachine.price w L j n≤1+n*(13*layerPolynomial w L+3) := by
  induction n generalizing j with
  | zero => simp [RecipeGreedyTraceMachine.price]
  | succ n ih =>
    have h1 := layer_sum_le w L j n (by omega)
    have h2 := ih (j+1) (by omega)
    rw [RecipeGreedyTraceMachine.price,Nat.succ_mul]
    omega

theorem layer_mono {w w' L L' : ℕ} (hw : w≤w') (hL : L≤L') :
    layerPolynomial w L≤layerPolynomial w' L' := by
  unfold layerPolynomial trialPolynomial exchangePolynomial
    RecipeGreedyTrialArithmetic.price RecipeBaseFactorMachine.price RecipeRaisedFactorMachine.price
    RecipeWorkspaceTapeMachine.price RecipePowerMachine.price RecipePowerMachine.localPrice
    RecipeReserveMachine.levelMajorant
  unfold RecipePowerMachine.localPrice
  gcongr

def greedyPolynomial (A u : ℕ) : ℕ :=
  let L := u^(A+1)
  let w := 96*L^2+u+13
  RectanglePhysicalStockBound.stockPolynomial A u u L w u+1+(1+L*(13*layerPolynomial w L+3))

theorem physical_greedy_uniform (A u R : ℕ) (hR : 0<R) (hR' : R<2^u) :
    RectangleGreedyTraceMachine.price A u R≤greedyPolynomial A u := by
  let L := lastLevel A R+1
  let w := W L R
  let L' := u^(A+1)
  let w' := 96*L'^2+u+13
  let d := depth A R
  have hs := RectanglePhysicalStockBound.physical_stock_uniform A u R hR hR'
  obtain ⟨he,hw⟩ := RectanglePhysicalSuffixBound.width_from_length A R u hR hR'
  have hL : L≤L' := (levels_poly_bits A R).trans (Nat.pow_le_pow_left he _)
  have hd : d≤L := Nat.findGreatest_le _
  have ht := trace_le w L 0 d (by omega)
  have hp := layer_mono hw hL
  have hc : d*(13*layerPolynomial w L+3)≤L'*(13*layerPolynomial w' L'+3) := by
    gcongr
    exact hd.trans hL
  change RectangleStockInitMachine.price A u R+1+RecipeGreedyTraceMachine.price w L 0 d≤
    RectanglePhysicalStockBound.stockPolynomial A u u L' w' u+1+(1+L'*(13*layerPolynomial w' L'+3))
  exact Nat.add_le_add (Nat.add_le_add_right hs 1) (ht.trans (Nat.add_le_add_left hc _))

end Patience.Orders.Query.RectanglePhysicalGreedyBound
