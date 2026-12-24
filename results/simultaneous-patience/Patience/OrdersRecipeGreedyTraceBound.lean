module
public import Patience.OrdersRecipeGreedyTraceTM2
public import Patience.OrdersRectanglePhysicalSuffixBound

/-! # Uniform polynomial clock for the actual standard stack trace

All quantities here bound the checked real TM2 transition paths.
Finite digit candidates contribute a fixed 13-term sum, and each
level does at most the explicit workspace- and width-polynomial cost. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGreedyTraceBound
open Patience.Orders.Binary

def exchangeBound (w L : ℕ) :=
  RecipeReserveBaseTM2.price L w+RecipeRaisedFactorTM2.price L w+
    2*(13+RecipePowerMachine.price w 12)+20*w^2+22*w+16+16*(w+3)+3

def trialBound (w L : ℕ) := exchangeBound w L+RecipeGreedyTrialArithmeticTM2.price w+1

def suffixBound (w L : ℕ) := 4*L+20+7*w+L*RecipeReserveTM2.levelMajorant w L

def layerBound (w L : ℕ) := suffixBound w L+12*(13*trialBound w L+2)+1+
  (1+exchangeBound w L+RecipeGreedyProductTM2.price w+3*(w+1))

def traceBound (w L : ℕ) := RecipeGreedyTraceTM2.price (layerBound w L) L

theorem exchange_price_le (w j L : ℕ) (hj : j≤L) (e : Fin 13) :
    RecipeExchangeResetTM2.price j w e≤exchangeBound w L := by
  have hb : RecipeReserveBaseTM2.price j w≤RecipeReserveBaseTM2.price L w := by
    unfold RecipeReserveBaseTM2.price RecipeReserveBasePrefixTM2.price RecipeWorkspaceTapeMachine.price
      RecipePowerMachine.price
    gcongr
  have hr : RecipeRaisedFactorTM2.price j w≤RecipeRaisedFactorTM2.price L w := by
    unfold RecipeRaisedFactorTM2.price RecipeRaisedPowerPrefixTM2.price RecipeWorkspaceTapeMachine.price
      RecipePowerMachine.price
    gcongr
  have left : RecipeExchangeSmallPower.price w (RecipeExchangeArithmetic.complement e)≤
      13+RecipePowerMachine.price w 12 := by
    have h := (RecipeExchangeArithmetic.complement e).isLt
    unfold RecipeExchangeSmallPower.price RecipePowerMachine.price
    gcongr <;> omega
  have right : RecipeExchangeSmallPower.price w e≤13+RecipePowerMachine.price w 12 := by
    have h := e.isLt
    unfold RecipeExchangeSmallPower.price RecipePowerMachine.price
    gcongr <;> omega
  unfold RecipeExchangeResetTM2.price RecipeGeneratedExchangeTM2.price RecipeExchangeArithmeticTM2.price
    RecipeExchangeArithmetic.price exchangeBound
  omega

theorem trial_price_le (w j L : ℕ) (hj : j≤L) (e : Fin 13) :
    RecipeGeneratedTrialTM2.price j w e≤trialBound w L := by
  have h := exchange_price_le w j L hj e
  unfold RecipeGeneratedTrialTM2.price trialBound
  omega

theorem suffix_price_le (w j n L : ℕ) (hj : j+1+n≤L) :
    RecipeGreedySuffixTM2.price w j n≤suffixBound w L := by
  have h := RecipeReserveTM2.slice_price_le w (j+1) n L hj
  have hm := Nat.mul_le_mul_right (RecipeReserveTM2.levelMajorant w L) (show n≤L by omega)
  unfold RecipeGreedySuffixTM2.price suffixBound
  omega

theorem layer_price_le (w j n L : ℕ) (hj : j+1+n≤L) (m : Fin 13) :
    RecipeGreedyLayerTM2.price w j n m≤layerBound w L := by
  have hs := suffix_price_le w j n L hj
  have he := exchange_price_le w j L (by omega) m
  have ht : RecipeGreedyDigitTM2.trialMajorant j w≤13*trialBound w L := by
    unfold RecipeGreedyDigitTM2.trialMajorant
    calc
      (∑ m : Fin 13, RecipeGeneratedTrialTM2.price j w m)≤∑ _m : Fin 13, trialBound w L :=
        Finset.sum_le_sum (fun m _ => trial_price_le w j L (by omega) m)
      _ = _ := by simp
  unfold RecipeGreedyLayerTM2.price RecipeGreedyLayerTM2.tailPrice RecipeLayerSelectTM2.price
    RecipeGreedyDigitTM2.price layerBound
  omega

theorem traceBound_mono {w w' L L' : ℕ} (hw : w≤w') (hL : L≤L') :
    traceBound w L≤traceBound w' L' := by
  unfold traceBound RecipeGreedyTraceTM2.price layerBound suffixBound trialBound exchangeBound
    RecipeReserveTM2.levelMajorant RecipeReserveBaseTM2.price RecipeReserveBasePrefixTM2.price
    RecipeWorkspaceTapeMachine.price RecipeRaisedFactorTM2.price RecipeRaisedPowerPrefixTM2.price
    RecipeRaisedScaleTM2.price CapScaleTM2.price RecipePowerMachine.price RecipePowerMachine.localPrice
    RecipeGreedyTrialArithmeticTM2.price RecipeGreedyProductTM2.price RecipeStockTestTailTM2.price
    RecipeWorkspaceTapeMachine.price
  gcongr

theorem encoded_uniform (L R j n c : ℕ) (t : List Bool) (ht : t.length=W L R)
    (hc : 0<c) (hL : j+n≤L) (h : c*reserve j n≤R)
    (d : List (Fin 13)) (a : Bool) (v : RecipeTraceFrameTM2.Register) :
    let w := W L R
    ∃ k≤traceBound w L, ∃ e : Bool,
      ConditionalTM2.Ticks (Turing.TM2.step RecipeGreedyTraceTM2.machine) k
        (RecipeGreedyTraceTM2.initial a (List.replicate j ()) (List.replicate n ()) t
          (bits w R) (bits w c) d v)
        ⟨some (.done e),none,RecipeTraceFrameTM2.frame e (List.replicate (j+n) ()) [] t (bits w R)
          (bits w (pass R n j c)) ((RecipeGreedyTraceMachine.trace R n j c).reverse++d)⟩ := by
  intro w
  obtain ⟨k,hk,e,H⟩ := RecipeGreedyTraceTM2.encoded_trace L R j n c (layerBound w L) t ht hc hL h
    (fun j n h m => layer_price_le w j n L h m) d a v
  exact ⟨k,hk.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show n≤L by omega)) _),e,H⟩

end Patience.Orders.Query.RecipeGreedyTraceBound
