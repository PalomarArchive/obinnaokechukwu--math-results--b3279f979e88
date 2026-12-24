module
public import Patience.OrdersRecipeGreedyTraceTM2
public import Patience.OrdersChosenOrderDepthOneTapeTM2

/-! # Finite alphabet and controls for the exact source greedy trace

Encode each finite layer phase in an explicit finite sum of payloads.
All stored symbols have concrete finite alphabets. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGreedyTraceFinite
open Patience.Orders.Binary

private instance : Finite RecipePowerLoopTM2.Phase := by
  let f : RecipePowerLoopTM2.Phase → Bool ⊕ (Bool × SqrtSquareWireTM2.Phase) ⊕ (Bool × MultiplicationTM2.Phase) ⊕ Bool ⊕ Bool
    | .ready x0 => .inl x0
    | .wire x0 x1 => .inr (.inl (x0,x1))
    | .mul x0 x1 => .inr (.inr (.inl (x0,x1)))
    | .clear x0 => .inr (.inr (.inr (.inl x0)))
    | .done x0 => .inr (.inr (.inr (.inr (x0))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipePowerTM2.Phase := by
  let f : RecipePowerTM2.Phase → SpanWordTransformTM2.Phase ⊕ RecipePowerLoopTM2.Phase ⊕ Unit
    | .lit x0 => .inl x0
    | .pow x0 => .inr (.inl x0)
    | .done => .inr (.inr (()))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite RecipeReserveBasePrefixTM2.Phase := by
  let f : RecipeReserveBasePrefixTM2.Phase → Bool ⊕ RecipeWorkspaceTM2.Phase ⊕ Bool ⊕ SpanWordTransformTM2.Phase ⊕ RecipePowerTM2.Phase ⊕ Unit
    | .seed x0 => .inl x0
    | .work x0 => .inr (.inl x0)
    | .trim x0 => .inr (.inr (.inl x0))
    | .lit x0 => .inr (.inr (.inr (.inl x0)))
    | .pow x0 => .inr (.inr (.inr (.inr (.inl x0))))
    | .done => .inr (.inr (.inr (.inr (.inr (())))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite CapScaleTM2.Phase := by
  let f : CapScaleTM2.Phase → SpanWordTransformTM2.Phase ⊕ SqrtSquareWireTM2.Phase ⊕ MultiplicationTM2.Phase ⊕ Unit
    | .lit x0 => .inl x0
    | .wire x0 => .inr (.inl x0)
    | .mul x0 => .inr (.inr (.inl x0))
    | .done => .inr (.inr (.inr (())))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite RecipeReserveBaseTM2.Phase := by
  let f : RecipeReserveBaseTM2.Phase → RecipeReserveBasePrefixTM2.Phase ⊕ Bool ⊕ (Bool × CapIncrementTM2.Phase) ⊕ (Bool × CapScaleTM2.Phase) ⊕ Bool
    | .pref x0 => .inl x0
    | .prepare x0 => .inr (.inl x0)
    | .incr x0 x1 => .inr (.inr (.inl (x0,x1)))
    | .scale x0 x1 => .inr (.inr (.inr (.inl (x0,x1))))
    | .done x0 => .inr (.inr (.inr (.inr (x0))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeReserveNodeTM2.Phase := by
  let f : RecipeReserveNodeTM2.Phase → RecipeReserveBaseTM2.Phase ⊕ (Bool × Fin 13) ⊕ (Bool × RecipePowerTM2.Phase) ⊕ (Bool × Bool × RecipeReserveReturnStack.Phase) ⊕ Bool
    | .prev x0 => .inl x0
    | .seed x0 x1 => .inr (.inl (x0,x1))
    | .pow x0 x1 => .inr (.inr (.inl (x0,x1)))
    | .pack x0 x1 x2 => .inr (.inr (.inr (.inl (x0,x1,x2))))
    | .done x0 => .inr (.inr (.inr (.inr (x0))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeReserveDescentTM2.Phase := by
  let f : RecipeReserveDescentTM2.Phase → RecipeReserveNodeTM2.Phase ⊕ (Bool × Fin 7) ⊕ Unit
    | .node x0 => .inl x0
    | .clear x0 x1 => .inr (.inl (x0,x1))
    | .done => .inr (.inr (()))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeReserveUnwindTM2.Phase := by
  let f : RecipeReserveUnwindTM2.Phase → RecipeReserveReturnStack.Phase ⊕ SqrtSquareWireTM2.Phase ⊕ MultiplicationTM2.Phase ⊕ Unit ⊕ Unit ⊕ Unit
    | .frame x0 => .inl x0
    | .wire x0 => .inr (.inl x0)
    | .mul x0 => .inr (.inr (.inl x0))
    | .left => .inr (.inr (.inr (.inl ())))
    | .right => .inr (.inr (.inr (.inr (.inl ()))))
    | .done => .inr (.inr (.inr (.inr (.inr (())))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite RecipeReserveTM2.Phase := by
  let f : RecipeReserveTM2.Phase → Unit ⊕ RecipeReserveDescentTM2.Phase ⊕ Unit ⊕ Unit ⊕ SpanWordTransformTM2.Phase ⊕ Bool ⊕ (Bool × RecipeReserveUnwindTM2.Phase) ⊕ Bool
    | .ready => .inl ()
    | .desc x0 => .inr (.inl x0)
    | .bumpLevel => .inr (.inr (.inl ()))
    | .bumpDepth => .inr (.inr (.inr (.inl ())))
    | .lit x0 => .inr (.inr (.inr (.inr (.inl x0))))
    | .back x0 => .inr (.inr (.inr (.inr (.inr (.inl x0)))))
    | .unwind x0 x1 => .inr (.inr (.inr (.inr (.inr (.inr (.inl (x0,x1)))))))
    | .done x0 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (x0)))))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeStockTestTailTM2.Phase := by
  let f : RecipeStockTestTailTM2.Phase → SpanPacketTM2.Phase ⊕ Unit ⊕ ConditionalTM2.Phase ⊕ Unit ⊕ Bool ⊕ Bool ⊕ Bool
    | .packet x0 => .inl x0
    | .reset => .inr (.inl ())
    | .borrow x0 => .inr (.inr (.inl x0))
    | .flag => .inr (.inr (.inr (.inl ())))
    | .clearReserve x0 => .inr (.inr (.inr (.inr (.inl x0))))
    | .clearSelected x0 => .inr (.inr (.inr (.inr (.inr (.inl x0)))))
    | .done x0 => .inr (.inr (.inr (.inr (.inr (.inr (x0))))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite RecipeLiteral36TM2.Phase := by
  let f : RecipeLiteral36TM2.Phase → Unit ⊕ Bool ⊕ Unit ⊕ SpanWordTransformTM2.Phase ⊕ Unit
    | .take => .inl ()
    | .save x0 => .inr (.inl x0)
    | .emit => .inr (.inr (.inl ()))
    | .scan x0 => .inr (.inr (.inr (.inl x0)))
    | .done => .inr (.inr (.inr (.inr ())))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite RecipeRaisedScaleTM2.Phase := by
  let f : RecipeRaisedScaleTM2.Phase → RecipeLiteral36TM2.Phase ⊕ SqrtSquareWireTM2.Phase ⊕ MultiplicationTM2.Phase ⊕ Unit
    | .lit x0 => .inl x0
    | .wire x0 => .inr (.inl x0)
    | .mul x0 => .inr (.inr (.inl x0))
    | .done => .inr (.inr (.inr ()))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite RecipeRaisedPowerPrefixTM2.Phase := by
  let f : RecipeRaisedPowerPrefixTM2.Phase → Bool ⊕ RecipeWorkspaceTM2.Phase ⊕ (Fin 5) ⊕ SpanWordTransformTM2.Phase ⊕ RecipePowerTM2.Phase ⊕ Unit
    | .seed x0 => .inl x0
    | .work x0 => .inr (.inl x0)
    | .trim x0 => .inr (.inr (.inl x0))
    | .lit x0 => .inr (.inr (.inr (.inl x0)))
    | .pow x0 => .inr (.inr (.inr (.inr (.inl x0))))
    | .done => .inr (.inr (.inr (.inr (.inr ()))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite RecipeRaisedFactorTM2.Phase := by
  let f : RecipeRaisedFactorTM2.Phase → RecipeRaisedPowerPrefixTM2.Phase ⊕ Bool ⊕ (Bool × CapIncrementTM2.Phase) ⊕ (Bool × RecipeRaisedScaleTM2.Phase) ⊕ Bool
    | .pref x0 => .inl x0
    | .prepare x0 => .inr (.inl x0)
    | .incr x0 x1 => .inr (.inr (.inl (x0,x1)))
    | .scale x0 x1 => .inr (.inr (.inr (.inl (x0,x1))))
    | .done x0 => .inr (.inr (.inr (.inr x0)))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeExchangePowerTM2.Phase := by
  let f : RecipeExchangePowerTM2.Phase → (Fin 13) ⊕ RecipePowerTM2.Phase ⊕ Unit
    | .seed x0 => .inl x0
    | .power x0 => .inr (.inl x0)
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite RecipeExchangeArithmeticTM2.Phase := by
  let f : RecipeExchangeArithmeticTM2.Phase → ((Fin 13) × RecipeExchangePowerTM2.Phase) ⊕ (Bool × RecipeExchangePowerTM2.Phase) ⊕ (Bool × Bool × SqrtSquareWireTM2.Phase) ⊕ (Bool × Bool × MultiplicationTM2.Phase) ⊕ (Bool × Bool)
    | .left x0 x1 => .inl (x0,x1)
    | .right x0 x1 => .inr (.inl (x0,x1))
    | .wire x0 x1 x2 => .inr (.inr (.inl (x0,x1,x2)))
    | .mul x0 x1 x2 => .inr (.inr (.inr (.inl (x0,x1,x2))))
    | .done x0 x1 => .inr (.inr (.inr (.inr (x0,x1))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeGeneratedExchangeTM2.Phase := by
  let f : RecipeGeneratedExchangeTM2.Phase → ((Fin 13) × RecipeReserveBaseTM2.Phase) ⊕ ((Fin 13) × Bool × RecipeRaisedFactorTM2.Phase) ⊕ ((Fin 13) × Bool × Bool × RecipeExchangeArithmeticTM2.Phase) ⊕ ((Fin 13) × Bool × Bool)
    | .base x0 x1 => .inl (x0,x1)
    | .raised x0 x1 x2 => .inr (.inl (x0,x1,x2))
    | .exchange x0 x1 x2 x3 => .inr (.inr (.inl (x0,x1,x2,x3)))
    | .parked x0 x1 x2 => .inr (.inr (.inr (x0,x1,x2)))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeExchangeResetTM2.Phase := by
  let f : RecipeExchangeResetTM2.Phase → RecipeGeneratedExchangeTM2.Phase ⊕ ((Fin 13) × Bool × Bool × (Fin 17)) ⊕ Unit
    | .generate x0 => .inl x0
    | .drain x0 x1 x2 x3 => .inr (.inl (x0,x1,x2,x3))
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeGreedyProductTM2.Phase := by
  let f : RecipeGreedyProductTM2.Phase → SqrtSquareWireTM2.Phase ⊕ MultiplicationTM2.Phase ⊕ Unit
    | .wire q => .inl q
    | .mul q => .inr (.inl q)
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite RecipeGreedyTrialArithmeticTM2.Phase := by
  let f : RecipeGreedyTrialArithmeticTM2.Phase → RecipeGreedyProductTM2.Phase ⊕ RecipeGreedyProductTM2.Phase ⊕ RecipeStockTestTailTM2.Phase ⊕ Bool ⊕ Bool ⊕ Bool
    | .first x0 => .inl x0
    | .second x0 => .inr (.inl x0)
    | .compare x0 => .inr (.inr (.inl x0))
    | .clearE x0 => .inr (.inr (.inr (.inl x0)))
    | .clearP x0 => .inr (.inr (.inr (.inr (.inl x0))))
    | .done x0 => .inr (.inr (.inr (.inr (.inr x0))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite RecipeGeneratedTrialTM2.Phase := by
  let f : RecipeGeneratedTrialTM2.Phase → RecipeExchangeResetTM2.Phase ⊕ RecipeGreedyTrialArithmeticTM2.Phase ⊕ Unit
    | .generate x0 => .inl x0
    | .trial x0 => .inr (.inl x0)
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite RecipeGreedyDigitTM2.Phase := by
  let f : RecipeGreedyDigitTM2.Phase → (Fin 13) ⊕ ((Fin 13) × RecipeGeneratedTrialTM2.Phase) ⊕ (Fin 13) ⊕ (Fin 13)
    | .ready x0 => .inl x0
    | .trial x0 x1 => .inr (.inl (x0,x1))
    | .after x0 => .inr (.inr (.inl x0))
    | .selected x0 => .inr (.inr (.inr x0))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeGreedySuffixTM2.Phase := by
  let f : RecipeGreedySuffixTM2.Phase → RecipeUnaryTwinTM2.Phase ⊕ RecipeUnaryTwinTM2.Phase ⊕ Unit ⊕ RecipeReserveTM2.Phase ⊕ Bool ⊕ Bool
    | .level x0 => .inl x0
    | .length x0 => .inr (.inl x0)
    | .bump => .inr (.inr (.inl ()))
    | .reserve x0 => .inr (.inr (.inr (.inl x0)))
    | .clean x0 => .inr (.inr (.inr (.inr (.inl x0))))
    | .done x0 => .inr (.inr (.inr (.inr (.inr x0))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite RecipeLayerSelectTM2.Phase := by
  let f : RecipeLayerSelectTM2.Phase → RecipeGreedySuffixTM2.Phase ⊕ (Bool × RecipeGreedyDigitTM2.Phase) ⊕ Unit
    | .suffix x0 => .inl x0
    | .digit x0 x1 => .inr (.inl (x0,x1))
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeGreedyLayerTM2.Phase := by
  let f : RecipeGreedyLayerTM2.Phase → RecipeLayerSelectTM2.Phase ⊕ (Bool × (Fin 13) × RecipeExchangeResetTM2.Phase) ⊕ (Bool × (Fin 13) × RecipeGreedyProductTM2.Phase) ⊕ (Bool × (Fin 13)) ⊕ (Fin 13) ⊕ (Fin 13) ⊕ (Fin 13)
    | .front x0 => .inl x0
    | .renew x0 x1 x2 => .inr (.inl (x0,x1,x2))
    | .product x0 x1 x2 => .inr (.inr (.inl (x0,x1,x2)))
    | .clearZ x0 x1 => .inr (.inr (.inr (.inl (x0,x1))))
    | .clearC x0 => .inr (.inr (.inr (.inr (.inl x0))))
    | .clearE x0 => .inr (.inr (.inr (.inr (.inr (.inl x0)))))
    | .done x0 => .inr (.inr (.inr (.inr (.inr (.inr x0)))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

instance traceFinite : Finite RecipeGreedyTraceTM2.Phase := by
  let f : RecipeGreedyTraceTM2.Phase → Bool ⊕ (Bool × RecipeGreedyLayerTM2.Phase) ⊕ Bool ⊕ Bool
    | .ready x0 => .inl x0
    | .layer x0 x1 => .inr (.inl (x0,x1))
    | .advance x0 => .inr (.inr (.inl x0))
    | .done x0 => .inr (.inr (.inr x0))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

instance baseSymbols (k : RecipeReserveBaseTM2.Bank) : Fintype (RecipeReserveBaseTM2.Alphabet k) := by
  rcases k with ((k|(k|k))|(k|k))
  · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype Bool)
  · exact RecipePowerTM2.bankSymbols k
  · exact inferInstanceAs (Fintype Bool)
  · exact inferInstanceAs (Fintype Bool)

instance raisedSymbols (k : RecipeRaisedFactorTM2.Bank) : Fintype (RecipeRaisedFactorTM2.Alphabet k) := by
  rcases k with ((k|(k|k))|(k|k))
  · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype Bool)
  · exact RecipePowerTM2.bankSymbols k
  · exact inferInstanceAs (Fintype Bool)
  · exact inferInstanceAs (Fintype Bool)

instance generatedSymbols (k : RecipeGeneratedExchangeTM2.Bank) :
    Fintype (RecipeGeneratedExchangeTM2.Alphabet k) := by
  rcases k with (k|(k|(k|(k|k))))
  · exact baseSymbols k
  · exact raisedSymbols k
  · exact RecipePowerTM2.bankSymbols k
  · exact RecipePowerTM2.bankSymbols k
  · exact inferInstanceAs (Fintype Bool)

instance traceSymbols (k : RecipeTraceFrameTM2.Bank) : Fintype (RecipeTraceFrameTM2.Alphabet k) := by
  rcases k with ((((k|k)|((k|k)|k))|k)|k)
  · exact inferInstanceAs (Fintype Unit)
  · exact ChosenOrderDepthTM2.reserveSymbols k
  · exact generatedSymbols k
  · exact inferInstanceAs (Fintype Bool)
  · exact inferInstanceAs (Fintype Bool)
  · exact inferInstanceAs (Fintype Bool)
  · exact inferInstanceAs (Fintype (Fin 13))

instance traceBanks : Fintype RecipeTraceFrameTM2.Bank := inferInstanceAs (Fintype (RecipeTraceFrameTM2.Core ⊕ Unit))

end Patience.Orders.Query.RecipeGreedyTraceFinite
