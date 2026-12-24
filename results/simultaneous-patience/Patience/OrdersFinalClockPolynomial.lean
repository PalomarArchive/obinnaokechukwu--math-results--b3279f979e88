module
public import Patience.OrdersRectangleGeometryTraceTM2
public import Patience.OrdersActualPreparedReaderClock
public import Patience.OrdersRecipeTourTermScoreMachine
public import Patience.OrdersRecipeTranscriptFinite

/-! # Fixed-parameter polynomial clock closure
A natural coefficient and a positive degree bound every value of
the exact physical clock. The proof preserves constant parameters
and counts shifts of binary input width without replacing a raw
integer by its represented value. -/
@[expose] public section
namespace Patience.Orders.Query.FinalClockPolynomial

def Bounded (f : ℕ → ℕ) : Prop := ∃ a d : ℕ, 1≤d ∧ ∀ u, f u≤a*(u+1)^d

theorem const (a : ℕ) : Bounded (fun _=>a) := by
  refine ⟨a,1,by decide,?_⟩
  intro u
  simp only [pow_one]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem identity : Bounded (fun u=>u) := ⟨1,1,by decide,by intro u; simp⟩

theorem mono {f g : ℕ→ℕ} (h : Bounded g) (hf : ∀ u,f u≤g u) : Bounded f := by
  obtain ⟨a,d,hd,h⟩ := h
  exact ⟨a,d,hd,fun u=>(hf u).trans (h u)⟩

theorem add {f g : ℕ→ℕ} (hf : Bounded f) (hg : Bounded g) : Bounded (fun u=>f u+g u) := by
  obtain ⟨a,d,hd,hf⟩ := hf
  obtain ⟨b,e,he,hg⟩ := hg
  refine ⟨a+b,max d e,hd.trans (le_max_left ..),?_⟩
  intro u
  rw [Nat.add_mul]
  exact Nat.add_le_add ((hf u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..))))
    ((hg u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..))))

theorem mul {f g : ℕ→ℕ} (hf : Bounded f) (hg : Bounded g) : Bounded (fun u=>f u*g u) := by
  obtain ⟨a,d,hd,hf⟩ := hf
  obtain ⟨b,e,he,hg⟩ := hg
  refine ⟨a*b,d+e,by omega,?_⟩
  intro u
  calc
    _ ≤ (a*(u+1)^d)*(b*(u+1)^e) := Nat.mul_le_mul (hf u) (hg u)
    _ = _ := by rw [pow_add]; ring

theorem power {f : ℕ→ℕ} (hf : Bounded f) (n : ℕ) : Bounded (fun u=>(f u)^n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using mul ih hf

theorem maximum {f g : ℕ→ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun u=>max (f u) (g u)) :=
  mono (add hf hg) (fun _=>max_le_iff.mpr ⟨Nat.le_add_right ..,Nat.le_add_left ..⟩)

/-- A fixed constant shift of the binary width remains polynomial. -/
theorem shift {f : ℕ→ℕ} (hf : Bounded f) (c : ℕ) : Bounded (fun u=>f (u+c)) := by
  obtain ⟨a,d,hd,hf⟩ := hf
  refine ⟨a*(c+1)^d,d,hd,?_⟩
  intro u
  have h : u+c+1≤(c+1)*(u+1) := by nlinarith
  calc
    _ ≤ a*(u+c+1)^d := hf _
    _ ≤ a*((c+1)*(u+1))^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by rw [mul_pow,Nat.mul_assoc]


open Patience.Orders.Binary


open PreparedReaderPolynomial in
theorem reader (A : ℕ) : Bounded (readClock A) := by
  have hC : Bounded (cardinal A) := by
    unfold cardinal
    exact mul (const 27) (power identity (A+1))
  have hW : Bounded (paddedWidth A) := by
    unfold paddedWidth
    exact add (add (mul (const 96) (power (power identity (A+1)) 2)) identity) (const 13)
  have hT : Bounded (transferClock A) := by
    unfold transferClock
    exact add (add (mul (const 2) hC) (mul (const 2) (add hW (const 1)))) (const 3)
  have hD : Bounded (decodeClock A) := by
    unfold decodeClock
    dsimp only
    have hW' := add hW (const 1)
    exact add (add (add (mul (const 5) hW') (mul (const 3) hC)) (const 6))
      (mul hC (add (add (mul (const 22) (power hW' 2)) (mul (const 45) hW')) (const 14)))
  have hF : Bounded (fieldClock A) := by
    unfold fieldClock
    exact mul (const 542000) (power (add hC (const 1)) 5)
  have hH : Bounded (headClock A) := by
    unfold headClock
    exact add (add (add hT (mul (const 44) (power hW 2))) (mul (const 96) hW)) (const 28)
  have hE : Bounded (evalClock A) := by
    unfold evalClock
    exact add (add (add (add (add (mul (const 2) hW) (const 6))
      (mul (const 6) hC)) (const 10)) (mul (const 2) hD)) hF
  have hA : Bounded (answerClock A) := by
    unfold answerClock
    exact add (add hE (const 1)) (mul (const 172)
      (add (add (add hW hC) (mul (const 4) hE)) (const 1)))
  unfold readClock fullHeadClock
  exact add (mul identity (add (add (add (add hH hA) (mul (const 17) hW)) (const 22)) (const 4))) (const 3)

theorem score : Bounded RecipeTourTermScoreMachine.price := by
  unfold RecipeTourTermScoreMachine.price RecipeTourBodyScoreMachine.price
  exact add (add (add (mul (const 91) identity) (const 52)) (mul (const 35) identity)) (const 21)


private theorem cap_clock : Bounded CapTM2.price := by
  unfold CapTM2.price
  have h3 := add identity (const 3)
  have hq : Bounded (fun u=>CapPreTM2.price u) := by
    unfold CapPreTM2.price
    dsimp only
    exact add (add (add (mul (const 5) identity) (mul (const 20) (power h3 2))) (mul (const 90) h3)) (const 58)
  have hS : Bounded (fun u=>RawSqrtMachine.price (u+3)) := by
    unfold RawSqrtMachine.price sqrtWidth SqrtLoopMachine.localPrice
    have hW := add (mul (const 2) h3) (const 1)
    exact add (add (mul h3 (add (add (mul (const 20) (power hW 2)) (mul (const 55) hW)) (const 25)))
      (mul (const 12) h3)) (const 8)
  have hP : Bounded (fun u=>CapPostTM2.price (u+3)) := by
    unfold CapPostTM2.price
    exact add (add (mul (const 22) (power h3 2)) (mul (const 100) h3)) (const 49)
  exact add (add (add hq hS) (const 1)) hP

theorem compose {f g : ℕ→ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun u=>f (g u)) := by
  obtain ⟨a,d,hd,hf⟩ := hf
  obtain ⟨b,e,he,hg⟩ := hg
  refine ⟨a*(b+1)^d,e*d,by have h := Nat.mul_pos (by omega : 0<e) (by omega : 0<d); omega,?_⟩
  intro u
  have h1 : 1≤(u+1)^e := Nat.one_le_pow _ _ (by omega)
  have h2 : g u+1≤(b+1)*(u+1)^e := by
    rw [Nat.add_mul,Nat.one_mul]
    have := hg u
    omega
  calc
    _ ≤ a*(g u+1)^d := hf _
    _ ≤ a*((b+1)*(u+1)^e)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = _ := by rw [mul_pow,←pow_mul,Nat.mul_assoc]

private theorem levels_clock (A : ℕ) : Bounded (ChosenOrderBuildLevelsTM2.widthTicks A) := by
  have h1 := add identity (const 1)
  have hW := add (mul h1 (const (A+1))) (const 5)
  have p0 : Bounded (ChosenOrderPrefixTM2.prefixTicks A) := by
    unfold ChosenOrderPrefixTM2.prefixTicks
    exact add (add (add (mul (const 8) identity) (const 7))
      (add (mul (const (A+1)) (add (mul (const 5) h1) (const 6))) (const 9))) (const 2)
  have p1 : Bounded (ChosenOrderSeedsTM2.prefixTicks A) := by
    unfold ChosenOrderSeedsTM2.prefixTicks
    exact add (add p0 (add (mul (const 5) hW) (const 2))) (const 1)
  have p2 : Bounded (ChosenOrderLengthTM2.prefixTicks A) := by
    unfold ChosenOrderLengthTM2.prefixTicks
    exact add (add p1 (mul h1 (add (mul (const 28) hW) (const 17)))) (const 4)
  have p3 : Bounded (ChosenOrderDivisorTM2.prefixTicks A) := by
    unfold ChosenOrderDivisorTM2.prefixTicks
    exact add (add p2 (mul (const 12) hW)) (const 11)
  have p4 : Bounded (fun u=>RecipeLevelsCoreTM2.price A (u+1)) := by
    unfold RecipeLevelsCoreTM2.price initWidth RecipePowerMachine.price RecipePowerMachine.localPrice
      RecipeLogTM2.parsedLogPrice RecipeLogTM2.localPrice
    dsimp only
    have hP := add (add (mul (const 20) (power hW 2)) (mul (const 23) hW)) (const 9)
    have hL := add (add (mul (const 22) (power hW 2)) (mul (const 85) hW)) (const 39)
    exact add (add (add (add (add (mul (const (A+1)) hP) (mul (const 7) hW)) (const 5))
      (add (mul hW hL) (const 4))) (mul (const 26) hW)) (const 20)
  unfold ChosenOrderBuildLevelsTM2.widthTicks
  exact add (add p3 p4) (const 1)

private theorem workspace_clock {w n : ℕ→ℕ} (hw : Bounded w) (hn : Bounded n) :
    Bounded (fun u=>RecipeWorkspaceTapeMachine.price (w u) (n u)) := by
  unfold RecipeWorkspaceTapeMachine.price
  exact add (mul hn (add (mul (const 5) hw) (const 6))) (const 8)

private theorem unary_clock {w n : ℕ→ℕ} (hw : Bounded w) (hn : Bounded n) :
    Bounded (fun u=>RecipeBinaryToUnaryMachine.price (w u) (n u)) := by
  unfold RecipeBinaryToUnaryMachine.price
  exact add (add (add (mul (const 5) hw) (const 3))
    (mul (add (mul (const 3) hn) (const 3)) hw)) (const 1)

private theorem local_power_clock {w : ℕ→ℕ} (hw : Bounded w) :
    Bounded (fun u=>RecipePowerMachine.localPrice (w u)) := by
  unfold RecipePowerMachine.localPrice
  exact add (add (mul (const 20) (power hw 2)) (mul (const 23) hw)) (const 9)

private theorem power_clock {w n : ℕ→ℕ} (hw : Bounded w) (hn : Bounded n) :
    Bounded (fun u=>RecipePowerMachine.price (w u) (n u)) := by
  unfold RecipePowerMachine.price
  exact add (add (mul hn (local_power_clock hw)) (mul (const 7) hw)) (const 5)

private theorem level_majorant {w L : ℕ→ℕ} (hw : Bounded w) (hL : Bounded L) :
    Bounded (fun u=>RecipeReserveTM2.levelMajorant (w u) (L u)) := by
  unfold RecipeReserveTM2.levelMajorant
  exact add (add (add (add (mul (const 10) hL)
    (mul (add (mul (const 2) hL) (const 15)) (local_power_clock hw)))
    (mul (const 40) (power hw 2))) (mul (const 110) hw)) (const 150)

private theorem stock_frame_poly {w L ell : ℕ→ℕ} (hw : Bounded w) (hL : Bounded L)
    (he : Bounded ell) : Bounded (fun u=>StockInputFrameTM2.price (w u) (L u) (ell u)) := by
  have hwidth : Bounded (fun u=>StockInputFrameTM2.widthBudget (L u)) := by
    unfold StockInputFrameTM2.widthBudget
    exact add (mul (const 96) (power hL 2)) (const 13)
  have hpad : Bounded (fun u=>RecipeStockWidthPaddingMachine.price (L u)) := by
    unfold RecipeStockWidthPaddingMachine.price
    exact add (add (add (workspace_clock hL (const 1)) (workspace_clock hL hL))
      (workspace_clock (power hL 2) (const 96))) (const 122)
  unfold StockInputFrameTM2.price
  exact add (add (add (add (add (add (unary_clock hw hL) (const 2)) hpad)
    (const 1)) (mul (const 5) (add he hwidth))) (const 4)) (const 1)

private theorem stock_frame (A : ℕ) : Bounded (ChosenOrderStockFrameTM2.widthTicks A) := by
  unfold ChosenOrderStockFrameTM2.widthTicks
  have h1 := add identity (const 1)
  have hW : Bounded (fun u=>initWidth A (u+1)) := by
    unfold initWidth
    exact add (mul h1 (const (A+1))) (const 5)
  exact add (add (levels_clock A) (stock_frame_poly hW (power h1 (A+1)) h1)) (const 1)

private theorem chooser {w L : ℕ→ℕ} (hw : Bounded w) (hL : Bounded L) :
    Bounded (fun u=>RecipeStockChooserTM2.price (w u) (L u) (L u)) := by
  have ht : Bounded (fun u=>RecipeStockTestTailTM2.price (w u)) := by
    unfold RecipeStockTestTailTM2.price
    exact add (mul (const 23) hw) (const 15)
  unfold RecipeStockChooserTM2.price RecipeStockChooserTM2.attempt
  exact add (mul hL (add (add (add (mul (const 7) hw) (const 10)) (mul hL (level_majorant hw hL))) ht)) (const 2)

private theorem order_depth (A : ℕ) : Bounded (ChosenOrderDepthTM2.widthTicks A) := by
  unfold ChosenOrderDepthTM2.widthTicks
  dsimp only
  have hL := power (add identity (const 1)) (A+1)
  have hw := add (add (add (mul (const 96) (power hL 2)) identity) (const 1)) (const 13)
  exact add (add (stock_frame A) (chooser hw hL)) (const 1)

private theorem stock_poly {w L : ℕ→ℕ} (hw : Bounded w) (hL : Bounded L) :
    Bounded (fun u=>ChosenOrderStockInitTM2.stockPolynomial (w u) (L u)) := by
  have hQ : Bounded (fun u=>StartStockQuotientTailTM2.price (w u)) := by
    unfold StartStockQuotientTailTM2.price
    exact add (add (mul (const 22) (power hw 2)) (mul (const 52) hw)) (const 19)
  have hLog : Bounded (fun u=>StartStockLogTailTM2.price (w u)) := by
    unfold StartStockLogTailTM2.price RecipeLogTM2.parsedLogPrice RecipeLogTM2.localPrice
    exact add (add (add (mul hw (add (add (mul (const 22) (power hw 2)) (mul (const 85) hw)) (const 39)))
      (const 4)) (mul (const 12) hw)) (const 17)
  have hDy : Bounded (fun u=>StartStockDyadicTM2.price (w u) (w u)) := by
    unfold StartStockDyadicTM2.price StartStockDyadicTailTM2.price
    exact add (add (add (unary_clock hw hw) (const 2))
      (add (add (add (workspace_clock hw (const 1)) (power_clock hw hw)) (mul (const 7) hw)) (const 15))) (const 1)
  unfold ChosenOrderStockInitTM2.stockPolynomial
  exact add (add (add (add (add (mul (const 7) hw) (const 11)) (mul hL (level_majorant hw hL))) hQ) hLog) hDy

private theorem order_stock (A : ℕ) : Bounded (ChosenOrderStockInitTM2.widthTicks A) := by
  unfold ChosenOrderStockInitTM2.widthTicks
  dsimp only
  have hL := power (add identity (const 1)) (A+1)
  have hw := add (add (add (mul (const 96) (power hL 2)) identity) (const 1)) (const 13)
  exact add (add (order_depth A) (stock_poly hw hL)) (const 1)


private theorem raised_prefix {w L : ℕ→ℕ} (hw : Bounded w) (hL : Bounded L) :
    Bounded (fun u=>RecipeRaisedPowerPrefixTM2.price (L u) (w u)) := by
  unfold RecipeRaisedPowerPrefixTM2.price
  exact add (add (add (workspace_clock hL (const 2))
    (power_clock hw (add (mul (const 2) hL) (const 1)))) (mul (const 7) hw)) (const 15)

private theorem base_factor {w L : ℕ→ℕ} (hw : Bounded w) (hL : Bounded L) :
    Bounded (fun u=>RecipeReserveBaseTM2.price (L u) (w u)) := by
  unfold RecipeReserveBaseTM2.price RecipeReserveBasePrefixTM2.price CapScaleTM2.price
  have hP := add (add (add (workspace_clock hL (const 2))
    (power_clock hw (add (mul (const 2) hL) (const 3)))) (mul (const 7) hw)) (const 12)
  have hS := add (add (mul (const 20) (power hw 2)) (mul (const 29) hw)) (const 12)
  exact add (add (add (add hP (mul (const 26) hw)) (const 14)) hS) (const 2)

private theorem raised_factor {w L : ℕ→ℕ} (hw : Bounded w) (hL : Bounded L) :
    Bounded (fun u=>RecipeRaisedFactorTM2.price (L u) (w u)) := by
  unfold RecipeRaisedFactorTM2.price RecipeRaisedScaleTM2.price
  have hS := add (add (mul (const 20) (power hw 2)) (mul (const 29) hw)) (const 13)
  exact add (add (add (add (raised_prefix hw hL) (mul (const 26) hw)) (const 14)) hS) (const 2)

private theorem greedy_product {w : ℕ→ℕ} (hw : Bounded w) :
    Bounded (fun u=>RecipeGreedyProductTM2.price (w u)) := by
  unfold RecipeGreedyProductTM2.price
  exact add (add (mul (const 20) (power hw 2)) (mul (const 22) hw)) (const 8)

private theorem trace_poly {w L : ℕ→ℕ} (hw : Bounded w) (hL : Bounded L) :
    Bounded (fun u=>RecipeGreedyTraceBound.traceBound (w u) (L u)) := by
  have h1 := add hw (const 1)
  have hE : Bounded (fun u=>RecipeGreedyTraceBound.exchangeBound (w u) (L u)) := by
    unfold RecipeGreedyTraceBound.exchangeBound
    exact add (add (add (add (add (add (add (base_factor hw hL) (raised_factor hw hL))
      (mul (const 2) (add (const 13) (power_clock hw (const 12))))) (mul (const 20) (power hw 2)))
      (mul (const 22) hw)) (const 16)) (mul (const 16) (add hw (const 3)))) (const 3)
  have hT : Bounded (fun u=>RecipeGreedyTraceBound.trialBound (w u) (L u)) := by
    unfold RecipeGreedyTraceBound.trialBound RecipeGreedyTrialArithmeticTM2.price RecipeStockTestTailTM2.price
    have hA := add (add (add (mul (const 2) (greedy_product hw))
      (add (mul (const 23) hw) (const 15))) (mul (const 2) h1)) (const 1)
    exact add (add hE hA) (const 1)
  have hS : Bounded (fun u=>RecipeGreedyTraceBound.suffixBound (w u) (L u)) := by
    unfold RecipeGreedyTraceBound.suffixBound
    exact add (add (add (mul (const 4) hL) (const 20)) (mul (const 7) hw)) (mul hL (level_majorant hw hL))
  have hLayer : Bounded (fun u=>RecipeGreedyTraceBound.layerBound (w u) (L u)) := by
    unfold RecipeGreedyTraceBound.layerBound
    exact add (add (add hS (mul (const 12) (add (mul (const 13) hT) (const 2)))) (const 1))
      (add (add (add (const 1) hE) (greedy_product hw)) (mul (const 3) h1))
  unfold RecipeGreedyTraceBound.traceBound RecipeGreedyTraceTM2.price
  exact add (mul hL (add hLayer (const 3))) (const 1)

private theorem order_trace (A : ℕ) : Bounded (ChosenOrderTraceTM2.timeBound A) := by
  unfold ChosenOrderTraceTM2.timeBound
  dsimp only
  have hL := power (add identity (const 1)) (A+1)
  have hw := add (add (add (mul (const 96) (power hL 2)) identity) (const 1)) (const 13)
  exact add (add (add (order_stock A) (trace_poly hw hL)) (mul (const 8) hw)) (const 9)

private theorem paley_record {w L : ℕ→ℕ} (hw : Bounded w) (hL : Bounded L) :
    Bounded (fun u=>RecipePaleyRecordTM2.price (L u) (w u)) := by
  have h1 := add hw (const 1)
  have hp : Bounded (fun u=>RecipePaleyPrepareTM2.price (L u) (w u+1)) := by
    unfold RecipePaleyPrepareTM2.price
    exact add (add (add (add (raised_prefix h1 hL) (mul (const 26) h1)) (const 14))
      (workspace_clock hL (const 2))) (const 8)
  unfold RecipePaleyRecordTM2.price
  exact add (add (add hp (add (mul (const 2) (add h1 (add (mul (const 2) hL) (const 1)))) (const 6)))
    (mul (const 4) (add hw (const 2)))) (const 1)

private theorem emission_layer {w L : ℕ→ℕ} (hw : Bounded w) (hL : Bounded L) :
    Bounded (fun u=>RecipeGreedySuffixRecordsTM2.layerBound (w u) (L u)) := by
  have h1 := add hw (const 1)
  have hB : Bounded (fun u=>RecipeRecordGroupTM2.basePrice (w u) (L u)) := by
    unfold RecipeRecordGroupTM2.basePrice
    exact add (add (mul (const 2) (add (mul (const 9) h1) (const 12)))
      (paley_record hw (add hL (const 1)))) (const 3)
  have hR : Bounded (fun u=>RecipeRecordGroupTM2.raisedPrice (w u) (L u)) := by
    unfold RecipeRecordGroupTM2.raisedPrice
    exact add (add (add (mul (const 9) h1) (const 12)) (paley_record hw hL)) (const 2)
  unfold RecipeGreedySuffixRecordsTM2.layerBound
  exact add (mul (const 12) (add (add hB hR) (const 2))) (const 6)

private theorem order_factors (A : ℕ) : Bounded (ChosenOrderFactorsTM2.timeBound A) := by
  unfold ChosenOrderFactorsTM2.timeBound
  dsimp only
  have hL := power identity (A+1)
  have hw := add (add (mul (const 96) (power hL 2)) identity) (const 13)
  have h1 := add hw (const 1)
  have hE : Bounded (fun u=>ChosenOrderFactorsTM2.emissionBound
      (96*(u^(A+1))^2+u+13) (u^(A+1)) u) := by
    unfold ChosenOrderFactorsTM2.emissionBound
    exact add (add (add (add (add (mul (const 12) hw) (const 16))
      (mul identity (add (mul (const 9) h1) (const 13)))) (mul (const 2) hL))
      (mul hL (emission_layer hw hL))) (const 3)
  exact add (add (order_trace A) hE) (const 1)

private theorem order_prepared (A : ℕ) : Bounded (ChosenPreparedStreamTM2.timeBound A) := by
  have hL := power identity (A+1)
  have hw : Bounded (ChosenPreparedStreamTM2.maxWidth A) := by
    unfold ChosenPreparedStreamTM2.maxWidth
    exact add (add (mul (const 96) (power hL 2)) identity) (const 13)
  have h1 := add hw (const 1)
  have hRec : Bounded (ChosenPreparedStreamTM2.recordBound A) := by
    unfold ChosenPreparedStreamTM2.recordBound
    dsimp only
    exact add (add (mul identity (add (add (add (mul (const 20) (power h1 2))
      (mul (const 23) h1)) (const 12)) (mul (const 2) (mul (const 27) hL)))) identity) (const 2)
  unfold ChosenPreparedStreamTM2.timeBound
  exact add (add (add (add (order_factors A) (mul (const 7) h1)) (const 4)) hRec) (const 1)


private theorem numbered_geometry : Bounded RecipeNumberedGeometryMachine.price := by
  have hS : Bounded RecipeSquareShapeMachine.price := by
    unfold RecipeSquareShapeMachine.price
    exact add (add (mul (const 20) (power identity 2)) (mul (const 130) identity)) (const 65)
  have hC : Bounded RecipeGeometryShapeCopies.price := by
    unfold RecipeGeometryShapeCopies.price
    exact add (mul (const 28) identity) (const 16)
  have hP : Bounded RecipeLabelPrefixMachine.price := by
    unfold RecipeLabelPrefixMachine.price
    exact add (mul (const 91) identity) (const 62)
  have hB : Bounded RecipeLabelMachine.branchPrice := by
    unfold RecipeLabelMachine.branchPrice RecipeLabelBranchesMachine.price RecipeGridAddressMachine.price
    exact add (add (add (mul (const 63) identity) (const 33)) (const 1))
      (add (add (mul (const 22) (power identity 2)) (mul (const 59) identity)) (const 28))
  have hL : Bounded RecipeLabelMachine.price := by
    unfold RecipeLabelMachine.price
    exact add (add hP (const 1)) hB
  unfold RecipeNumberedGeometryMachine.price
  exact add (add (add hS hC) (mul (const 2) hL)) (const 4)

private theorem raw_prepared (A : ℕ) : Bounded (RectangleRawPreparedTM2.price A) := by
  have hC : Bounded RectangleRawCapTM2.price := by
    unfold RectangleRawCapTM2.price
    exact add (add (add (mul (const 93) identity) (const 355)) (const 1)) (shift cap_clock 5)
  unfold RectangleRawPreparedTM2.price
  exact add (add hC (const 1)) (shift (order_prepared A) 8)

private theorem prepared_geometry (A : ℕ) : Bounded (RectanglePreparedGeometryTM2.price A) := by
  have hW : Bounded (ChosenPreparedStreamTM2.maxWidth A) := by
    unfold ChosenPreparedStreamTM2.maxWidth
    exact add (add (mul (const 96) (power (power identity (A+1)) 2)) identity) (const 13)
  have hC : Bounded RectanglePreparedGeometryTM2.copyPrice := by
    unfold RectanglePreparedGeometryTM2.copyPrice SpanWordTransformMachine.price
    exact mul (const 5) (add (add (mul (const 7) identity) (const 3)) (const 1))
  have hR : Bounded (fun u=>RecipeRawGeometryOperandsMachine.price u
      (ChosenPreparedStreamTM2.maxWidth A (u+8)+1)) := by
    unfold RecipeRawGeometryOperandsMachine.price
    exact add (add (add (shift hW 8) (const 1)) (mul (const 16) identity)) (const 9)
  unfold RectanglePreparedGeometryTM2.price
  dsimp only
  exact add (add (add (add (add (raw_prepared A) (const 1)) hC) hR) numbered_geometry) (const 3)

theorem geometry (A : ℕ) : Bounded (RectangleGeometryTraceTM2.price A) := by
  have hH : Bounded (RectanglePayoffHeadTM2.price A) := by
    unfold RectanglePayoffHeadTM2.price
    exact add (maximum (add (mul (const 116) identity) (const 368)) (prepared_geometry A)) (const 1)
  have hCopy : Bounded RecipePreparedTypedGame.copyPrice := by
    unfold RecipePreparedTypedGame.copyPrice RecipeActionCopyMachine.price
    exact add (mul (const 2) (add (mul (const 14) identity) (const 9))) (const 2)
  have hTrace : Bounded RecipeTourTraceMachine.price := by
    unfold RecipeTourTraceMachine.price
    exact add (mul (const 426) identity) (const 238)
  unfold RectangleGeometryTraceTM2.price
  exact add (add (add hH hCopy) hTrace) (const 25)


open PreparedReaderPolynomial in
theorem transcript (A : ℕ) : Bounded (RecipeTranscriptTM2.transcriptClock A) := by
  have hC : Bounded (cardinal A) := mul (const 27) (power identity (A+1))
  have hW : Bounded (paddedWidth A) :=
    add (add (mul (const 96) (power (power identity (A+1)) 2)) identity) (const 13)
  have hS : Bounded (streamLength A) := mul identity (add (add hC hW) (const 4))
  unfold RecipeTranscriptTM2.transcriptClock
  exact add (add (add (mul (const 10) hS) (const 5))
    (mul (const 3) (add (add (add (add (mul (const 2) identity) (mul (const 16) hW)) (const 10))
      (reader A)) (const 4)))) (const 2)

theorem core (A : ℕ) : Bounded (fun u=>RectangleGeometryTraceTM2.price A u+
    RecipeTranscriptTM2.transcriptClock A (u+8)+RecipeTourTermScoreMachine.price u+11) :=
  add (add (add (geometry A) (shift (transcript A) 8)) score) (const 11)

theorem core_exact (A : ℕ) : Bounded (fun u=>RectangleGeometryTraceTM2.price A u+
    RecipeTranscriptTM2.transcriptClock A (u+8)+RecipeTourTermScoreMachine.price u+10) :=
  add (add (add (geometry A) (shift (transcript A) 8)) score) (const 10)

end Patience.Orders.Query.FinalClockPolynomial
