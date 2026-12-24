module
public import Patience.OrdersChosenOrderStockInitTM2
public import Patience.OrdersChosenOrderDepthOneTapeTM2

/-! Finite controller dictionary for the existing stock initializer.
All phases inject into finite sums of their actual component labels,
and the stack alphabets use the existing exact dependent types. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenOrderStockInitTM2
open Turing Function Patience.Orders.Binary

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
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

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
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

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
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeStockTestTM2.Phase := by
  let f : RecipeStockTestTM2.Phase → RecipeReserveTM2.Phase ⊕ (Bool × RecipeStockTestTailTM2.Phase) ⊕ Unit
    | .reserve x0 => .inl x0
    | .test x0 x1 => .inr (.inl (x0,x1))
    | .done => .inr (.inr (()))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeStockChooserTM2.Phase := by
  let f : RecipeStockChooserTM2.Phase → Bool ⊕ (Bool × RecipeStockTestTM2.Phase) ⊕ Bool ⊕ Bool
    | .ready x0 => .inl x0
    | .trial x0 x1 => .inr (.inl (x0,x1))
    | .lower x0 => .inr (.inr (.inl x0))
    | .done x0 => .inr (.inr (.inr (x0)))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipeBinaryToUnaryTM2.Phase := by
  let f : RecipeBinaryToUnaryTM2.Phase →
      SqrtSquareWireTM2.Phase ⊕ (RecipeUnaryDecodeTM2.Phase ⊕ Unit)
    | .wire q => .inl q
    | .count q => .inr (.inl q)
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite StartStockQuotientTailTM2.Phase := by
  let f : StartStockQuotientTailTM2.Phase → CapWidthTM2.Phase ⊕ (SqrtSquareWireTM2.Phase ⊕ (DivisionTM2.Phase ⊕ Unit))
    | .widen p => .inl p
    | .wire p => .inr (.inl p)
    | .divide p => .inr (.inr (.inl p))
    | .done => .inr (.inr (.inr ()))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite StartStockQuotientTM2.Phase := by
  let f : StartStockQuotientTM2.Phase → RecipeReserveTM2.Phase ⊕ ((Bool × StartStockQuotientTailTM2.Phase) ⊕ Unit)
    | .reserve p => .inl p
    | .test a p => .inr (.inl (a,p))
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite StartStockLogTailTM2.Phase := by
  let f : StartStockLogTailTM2.Phase → Unit ⊕ (SpanWordTransformTM2.Phase ⊕ (RecipeZeroSeedsTM2.Phase ⊕
      (RecipeLogTM2.Phase ⊕ (Unit ⊕ (Unit ⊕ Bool)))))
    | .trim => .inl ()
    | .lit p => .inr (.inl p)
    | .zeros p => .inr (.inr (.inl p))
    | .log p => .inr (.inr (.inr (.inl p)))
    | .readDividend => .inr (.inr (.inr (.inr (.inl ()))))
    | .readCount => .inr (.inr (.inr (.inr (.inr (.inl ())))))
    | .done a => .inr (.inr (.inr (.inr (.inr (.inr a)))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite StartStockLogTM2.Phase := by
  let f : StartStockLogTM2.Phase → StartStockQuotientTM2.Phase ⊕ (StartStockLogTailTM2.Phase ⊕ Unit)
    | .prev p => .inl p
    | .log p => .inr (.inl p)
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite StartStockDyadicTailTM2.Phase := by
  let f : StartStockDyadicTailTM2.Phase → Unit ⊕ (RecipeWorkspaceTM2.Phase ⊕ (Fin 6 ⊕
      (SpanWordTransformTM2.Phase ⊕ (RecipePowerTM2.Phase ⊕ Unit))))
    | .seed => .inl ()
    | .work p => .inr (.inl p)
    | .trim n => .inr (.inr (.inl n))
    | .lit p => .inr (.inr (.inr (.inl p)))
    | .pow p => .inr (.inr (.inr (.inr (.inl p))))
    | .done => .inr (.inr (.inr (.inr (.inr ()))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite StartStockDyadicTM2.Phase := by
  let f : StartStockDyadicTM2.Phase → RecipeBinaryToUnaryTM2.Phase ⊕ ((Bool × StartStockDyadicTailTM2.Phase) ⊕ Bool)
    | .decode p => .inl p
    | .dyadic a p => .inr (.inl (a,p))
    | .done a => .inr (.inr a)
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite StartStockTM2.Phase := by
  let f : StartStockTM2.Phase → StartStockLogTM2.Phase ⊕ ((Bool × StartStockDyadicTM2.Phase) ⊕ Unit)
    | .log p => .inl p
    | .dyadic a p => .inr (.inl (a,p))
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

instance phaseFinite : Finite Phase := by
  let f : Phase → ChosenOrderStockFrameTM2.Phase ⊕ ((Bool × RecipeStockChooserTM2.Phase) ⊕
      ((Bool × Bool × StartStockTM2.Phase) ⊕ (Bool × Bool)))
    | .pref p => .inl p
    | .choose a p => .inr (.inl (a,p))
    | .initStock a b p => .inr (.inr (.inl (a,b,p)))
    | .done a b => .inr (.inr (.inr (a,b)))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase

@[instance_reducible] def quotientTailSymbols : ∀ b : StartStockQuotientTailTM2.Bank, Fintype (StartStockQuotientTailTM2.Alphabet b)
  | .count => inferInstanceAs (Fintype Unit)
  | .cap | .stock | .wide | .wideScratch | .capScratch | .capRev | .quotient | .remainder | .save | .packet | .inner _ =>
    inferInstanceAs (Fintype Bool)
@[instance_reducible] def quotientSymbols : ∀ b : StartStockQuotientTM2.Bank, Fintype (StartStockQuotientTM2.Alphabet b)
  | .inl k => ChosenOrderDepthTM2.reserveSymbols k
  | .inr k => quotientTailSymbols k
@[instance_reducible] def logTailSymbols : ∀ b : StartStockLogTailTM2.Bank, Fintype (StartStockLogTailTM2.Alphabet b)
  | .inl k => RecipeZeroSeedsTM2.bankSymbols k
  | .inr (.inl _) => inferInstanceAs (Fintype Bool)
  | .inr (.inr k) => RecipeLogTM2.bankSymbols k
@[instance_reducible] def logSymbols : ∀ b : StartStockLogTM2.Bank, Fintype (StartStockLogTM2.Alphabet b)
  | .inl k => quotientSymbols k
  | .inr k => logTailSymbols k
@[instance_reducible] def dyadicTailSymbols : ∀ b : StartStockDyadicTailTM2.Bank, Fintype (StartStockDyadicTailTM2.Alphabet b)
  | .inl _ => inferInstanceAs (Fintype Unit)
  | .inr (.inl _) => inferInstanceAs (Fintype Bool)
  | .inr (.inr k) => RecipePowerTM2.bankSymbols k
@[instance_reducible] def dyadicSymbols : ∀ b : StartStockDyadicTM2.Bank, Fintype (StartStockDyadicTM2.Alphabet b)
  | .inl k => RecipeBinaryToUnaryTM2.bankSymbols k
  | .inr k => dyadicTailSymbols k
@[instance_reducible] def startSymbols : ∀ b : StartStockTM2.Bank, Fintype (StartStockTM2.Alphabet b)
  | .inl k => logSymbols k
  | .inr k => dyadicSymbols k
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .inl k => ChosenOrderDepthTM2.bankSymbols k
  | .inr k => startSymbols k

set_option synthInstance.maxSize 4096 in
theorem bank_finite : Finite Bank := inferInstanceAs (Finite (Prev ⊕ Child))

theorem control_finite : Finite Phase := inferInstance
set_option synthInstance.maxSize 4096 in
noncomputable instance bankFintype : Fintype Bank := inferInstanceAs (Fintype (Prev ⊕ Child))

end Patience.Orders.Query.ChosenOrderStockInitTM2
