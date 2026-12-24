module
public import Patience.OrdersRectanglePhysicalSuffixBound

/-! # Uniform polynomial bound for the actual raw stock preparation
The recursive reserve is majorized by its earlier proven real transition
bound. Initial width, log, reserve, descending stock chooser and stock
start all use the same actual charges as the established physical driver. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePhysicalStockBound

open Patience.Orders.Binary

def chooserPolynomial (A ell L w : ℕ) : ℕ :=
  RecipeBinaryToUnaryMachine.price (initWidth A ell) L+
  RecipeStockWidthPaddingMachine.price L+
  RecipeStockWidthFrameMachine.price ell (96*L^2+13)+
  RecipeStockChooserMachine.price w L L+3

def startPolynomial (w L E : ℕ) : ℕ :=
  (7*w+5+L*RecipeReserveMachine.levelMajorant w L)
  +22*w^2+52*w+20+w*RecipeLogMachine.localPrice w+12*w+15
  +RecipeBinaryToUnaryMachine.price w E+RecipeWorkspaceTapeMachine.price E 1
  +SpanWordTransformMachine.price w+RecipePowerMachine.price w E+10

def stockPolynomial (A u ell L w E : ℕ) : ℕ :=
  RectangleLevelMachine.price A u ell+1+chooserPolynomial A ell L w+1+startPolynomial w L E

theorem start_le (w L E d e : ℕ) (hd : d≤L) (he : e≤E) :
    RecipeStartStockMachine.price w d e≤startPolynomial w L E := by
  have hr := RecipeReserveMachine.price_majorant w 0 d L (by omega)
  have hm := Nat.mul_le_mul_right (RecipeReserveMachine.levelMajorant w L) hd
  have hB : RecipeBinaryToUnaryMachine.price w e≤RecipeBinaryToUnaryMachine.price w E := by
    unfold RecipeBinaryToUnaryMachine.price
    gcongr
  have hW : RecipeWorkspaceTapeMachine.price e 1≤RecipeWorkspaceTapeMachine.price E 1 := by
    unfold RecipeWorkspaceTapeMachine.price
    gcongr
  have hP : RecipePowerMachine.price w e≤RecipePowerMachine.price w E := by
    unfold RecipePowerMachine.price
    gcongr
  unfold RecipeStartStockMachine.price RecipeStartStockLog.price RecipeStartStockQuotient.price startPolynomial
  omega

theorem stock_bound (A u R : ℕ) :
    let ell := inputLength R
    let L := lastLevel A R+1
    let w := W L R
    RectangleStockInitMachine.price A u R≤stockPolynomial A u ell L w ell := by
  intro ell L w
  let d := depth A R
  let e := Nat.log 2 (R/stock d)
  have hD : d≤L := Nat.findGreatest_le _
  have hE : e≤ell := by
    have h := Nat.log_mono_right (b:=2) (Nat.div_le_self R (stock d))
    unfold ell inputLength
    omega
  have h := start_le w L ell d e hD hE
  unfold RectangleStockInitMachine.price RectangleStockDepthMachine.price stockPolynomial
  change (RectangleLevelMachine.price A u ell+1+chooserPolynomial A ell L w+1)+
      RecipeStartStockMachine.price w d e≤
    RectangleLevelMachine.price A u ell+1+chooserPolynomial A ell L w+1+startPolynomial w L ell
  omega

theorem chooser_mono (A : ℕ) {ell ell' L L' w w' : ℕ}
    (he : ell≤ell') (hL : L≤L') (hw : w≤w') :
    chooserPolynomial A ell L w≤chooserPolynomial A ell' L' w' := by
  unfold chooserPolynomial RecipeBinaryToUnaryMachine.price initWidth RecipeStockWidthPaddingMachine.price
    RecipeStockWidthFrameMachine.price RecipeStockChooserMachine.price RecipeStockChooserMachine.trialMajorant
    RecipeWorkspaceTapeMachine.price RecipeReserveMachine.levelMajorant RecipePowerMachine.localPrice
  gcongr

theorem start_mono {w w' L L' E E' : ℕ} (hw : w≤w') (hL : L≤L') (hE : E≤E') :
    startPolynomial w L E≤startPolynomial w' L' E' := by
  unfold startPolynomial RecipeReserveMachine.levelMajorant RecipeLogMachine.localPrice
    RecipeBinaryToUnaryMachine.price RecipeWorkspaceTapeMachine.price SpanWordTransformMachine.price
    RecipePowerMachine.price RecipePowerMachine.localPrice
  gcongr

theorem level_mono (A u : ℕ) {ell ell' : ℕ} (he : ell≤ell') :
    RectangleLevelMachine.price A u ell≤RectangleLevelMachine.price A u ell' := by
  unfold RectangleLevelMachine.price RecipeLevelsFromLengthMachine.price RecipeLevelsFromLengthMachine.setupPrice
    RecipeLevelsMachine.price initWidth RecipeWorkspaceTapeMachine.price
    RecipePowerMachine.price RecipePowerMachine.localPrice RecipeLogMachine.localPrice
  dsimp only
  gcongr

theorem physical_stock_uniform (A u R : ℕ) (hR : 0<R) (hR' : R<2^u) :
    RectangleStockInitMachine.price A u R≤
      stockPolynomial A u u (u^(A+1)) (96*(u^(A+1))^2+u+13) u := by
  obtain ⟨hU,hW⟩ := RectanglePhysicalSuffixBound.width_from_length A R u hR hR'
  have hL : lastLevel A R+1≤u^(A+1) :=
    (levels_poly_bits A R).trans (Nat.pow_le_pow_left hU _)
  have h1 := level_mono A u hU
  have h2 := chooser_mono A hU hL hW
  have h3 := start_mono hW hL hU
  apply (stock_bound A u R).trans
  unfold stockPolynomial
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right h1 1) h2) 1) h3

/-- The only u-only raw cap expression in the stock polynomial also
expands to nonnegative-coefficient arithmetic. -/
theorem raw_input_price_formula (u : ℕ) :
    RectangleRecipeInputMachine.price u=
      93*u+355+(5*(u+5)+42*(u+8)^2+190*(u+8)+103+
        ((u+8)*(20*(2*(u+8)+1)^2+55*(2*(u+8)+1)+25)+12*(u+8)+8))+
        1+(8*(u+8)+6) := by
  rfl

end Patience.Orders.Query.RectanglePhysicalStockBound
