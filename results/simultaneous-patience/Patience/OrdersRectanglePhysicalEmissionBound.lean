module
public import Patience.OrdersRectanglePhysicalGreedyBound

/-! # Uniform polynomial cost of actual recipe record emission and suffix fill
Actual compact digit reversal and one physical record per selected factor are
bounded by the known digit depth, fixed exchange repetition, and Paley degree.
The actual suffix machine charges one explicit width multiplication per record. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePhysicalEmissionBound

open Patience.Orders.Binary

def groupPolynomial (s L : ℕ) : ℕ :=
  2*RecipeFixedRecordMachine.price s+RecipePaleyRecordMachine.price s L+3

theorem paley_mono {s s' j j' : ℕ} (hs : s≤s') (hj : j≤j') :
    RecipePaleyRecordMachine.price s j≤RecipePaleyRecordMachine.price s' j' := by
  unfold RecipePaleyRecordMachine.price RecipePaleySizeDegree.price RecipePaleySizeDegree.prefixPrice
    RecipeWorkspaceTapeMachine.price RecipeFactorRecordWriter.price
    RecipePowerMachine.price RecipePowerMachine.localPrice
  gcongr

theorem group_le (b : Bool) (s j L : ℕ) (h : j+1≤L) :
    RecipeRecordRepeatMachine.groupPrice b s j≤groupPolynomial s L := by
  have hh : j≤L := by omega
  have g0 := paley_mono (s:=s) (s':=s) le_rfl h
  have g1 := paley_mono (s:=s) (s':=s) le_rfl hh
  cases b <;> simp only [RecipeRecordRepeatMachine.groupPrice,Bool.false_eq_true,ite_false,ite_true,
    RecipeRecordGroupMachine.basePrice,RecipeRecordGroupMachine.raisedPrice,groupPolynomial] <;> omega

def exchangePolynomial (s L : ℕ) : ℕ := 24*(groupPolynomial s L+2)+3

theorem exchange_le (s j L : ℕ) (h : j+1≤L) (m : Fin 13) :
    RecipeExchangeRecordMachine.price s j m≤exchangePolynomial s L := by
  have h0 := group_le false s j L h
  have h1 := group_le true s j L h
  have ha : m.val≤12 := by omega
  have hb : 12-m.val≤12 := Nat.sub_le ..
  have H (b : Bool) (n : ℕ) (hn : n≤12) :
      RecipeRecordRepeatMachine.price b s j n≤12*(groupPolynomial s L+2)+1 := by
    have hB := group_le b s j L h
    unfold RecipeRecordRepeatMachine.price
    gcongr
  have H0 := H false (12-m.val) hb
  have H1 := H true m.val ha
  unfold RecipeExchangeRecordMachine.price exchangePolynomial
  omega

theorem suffix_le (s j L : ℕ) (d : List (Fin 13)) (h : j+d.length≤L) :
    RecipeGreedySuffixRecordsMachine.price s j d≤1+d.length*(exchangePolynomial s L+3) := by
  induction d generalizing j with
  | nil => simp [RecipeGreedySuffixRecordsMachine.price]
  | cons m d ih =>
    have h0 := exchange_le s j L (by simp only [List.length_cons] at h;omega) m
    have h1 := ih (j+1) (by simp only [List.length_cons] at h;omega)
    rw [RecipeGreedySuffixRecordsMachine.price,List.length_cons,Nat.succ_mul]
    omega

def serializePolynomial (w L E : ℕ) : ℕ :=
  CapWidthMachine.price 1 w+RecipeTwoPrefixRecordsMachine.price (w+1) E+
    (1+L*(exchangePolynomial (w+1) L+3))+2*L+4

theorem serialize_le (w L E e : ℕ) (d : List (Fin 13)) (hd : d.length≤L) (he : e≤E) :
    RecipeRecordStreamMachine.price w e d≤serializePolynomial w L E := by
  have ht := suffix_le (w+1) 0 L d.reverse (by simpa using hd)
  have hm := Nat.mul_le_mul_right (exchangePolynomial (w+1) L+3) hd
  have hp : RecipeTwoPrefixRecordsMachine.price (w+1) e≤RecipeTwoPrefixRecordsMachine.price (w+1) E := by
    unfold RecipeTwoPrefixRecordsMachine.price
    gcongr
  unfold RecipeRecordStreamMachine.price serializePolynomial
  simp only [List.length_reverse] at ht
  omega

def suffixRecordPolynomial (w B : ℕ) : ℕ :=
  6*(w+1)+2*B+9+MultiplicationMachine.productPrice (w+1) (w+1)

theorem generation_le (w B : ℕ) (fs : List Factor)
    (hB : ∀ j, Factor.paley j∈fs → 3^(2*j+1)≤B) :
    TensorStreamGenerator.prefixCharge w fs≤fs.length*suffixRecordPolynomial w B := by
  induction fs with
  | nil => simp [TensorStreamGenerator.prefixCharge]
  | cons a as ih =>
    have h := RectanglePhysicalSuffixBound.degree_le B a (fun j e => hB j (e ▸ List.mem_cons_self))
    have hp := ih (fun j hj => hB j (List.mem_cons_of_mem _ hj))
    change TensorStreamGenerator.generationCharge w a+TensorStreamGenerator.prefixCharge w as≤
      (as.length+1)*suffixRecordPolynomial w B
    rw [Nat.succ_mul]
    have ha : TensorStreamGenerator.generationCharge w a≤suffixRecordPolynomial w B := by
      unfold TensorStreamGenerator.generationCharge suffixRecordPolynomial
      omega
    omega

theorem serialize_mono {w w' L L' E E' : ℕ} (hw : w≤w') (hL : L≤L') (he : E≤E') :
    serializePolynomial w L E≤serializePolynomial w' L' E' := by
  unfold serializePolynomial CapWidthMachine.price RecipeTwoPrefixRecordsMachine.price
    exchangePolynomial groupPolynomial
  gcongr
  all_goals first
    | exact paley_mono (by omega) hL
    | unfold RecipeFixedRecordMachine.price; omega

theorem generation_mono {w w' B B' : ℕ} (hw : w≤w') (hB : B≤B') :
    suffixRecordPolynomial w B≤suffixRecordPolynomial w' B' := by
  unfold suffixRecordPolynomial MultiplicationMachine.productPrice MultiplicationMachine.roundPrice
  gcongr

def emissionPolynomial (A u : ℕ) : ℕ :=
  let L := u^(A+1)
  let w := 96*L^2+u+13
  serializePolynomial w L u+1+SpanWordTransformMachine.price (w+1)+1+
    u*suffixRecordPolynomial w (27*L)+1

theorem physical_emission_uniform (A u R : ℕ) (hR : 0<R) (hR' : R<2^u) :
    RectanglePreparedTensorMachine.emitPrice A R≤emissionPolynomial A u := by
  let ell := inputLength R
  let L := lastLevel A R+1
  let w := W L R
  let L' := u^(A+1)
  let w' := 96*L'^2+u+13
  let d := depth A R
  let E := Nat.log 2 (R/stock d)
  let ds := RectanglePreparedTensorMachine.sourceDigits A R
  let fs := recipe A R
  obtain ⟨he,hw⟩ := RectanglePhysicalSuffixBound.width_from_length A R u hR hR'
  have hL : L≤L' := (levels_poly_bits A R).trans (Nat.pow_le_pow_left he _)
  have hd : d≤L := Nat.findGreatest_le _
  have hlen : ds.length≤L := by
    simpa only [ds,RectanglePreparedTensorMachine.sourceDigits,List.length_reverse,RectanglePreparedTensorMachine.trace_length,d] using hd
  have hE : E≤u := by
    have h := Nat.log_mono_right (b:=2) (Nat.div_le_self R (stock d))
    have hE' : E≤ell := by unfold ell inputLength E;omega
    exact hE'.trans he
  have hww : w≤w' := hw
  have hs : RecipeRecordStreamMachine.price w E ds≤serializePolynomial w' L' u :=
    (serialize_le w L u E ds hlen hE).trans (serialize_mono hww hL le_rfl)
  have hg := generation_le w (27*ell^(A+1)) fs (fun _ h => field_size_in_recipe A R h)
  have ht : fs.length≤u := ((recipe_length A R hR).trans (by simp [inputLength])).trans he
  have hB : 27*ell^(A+1)≤27*L' := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
  have hp : suffixRecordPolynomial w (27*ell^(A+1))≤suffixRecordPolynomial w' (27*L') :=
    generation_mono hww hB
  have hgood : TensorStreamGenerator.prefixCharge w fs≤u*suffixRecordPolynomial w' (27*L') :=
    hg.trans (Nat.mul_le_mul ht hp)
  have hword : SpanWordTransformMachine.price (w+1)≤SpanWordTransformMachine.price (w'+1) := by
    unfold SpanWordTransformMachine.price
    gcongr
  change RecipeRecordStreamMachine.price w E ds+1+SpanWordTransformMachine.price (w+1)+1+
    TensorStreamGenerator.prefixCharge w fs+1≤
    serializePolynomial w' L' u+1+SpanWordTransformMachine.price (w'+1)+1+
    u*suffixRecordPolynomial w' (27*L')+1
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hs 1) hword) 1) hgood) 1

end Patience.Orders.Query.RectanglePhysicalEmissionBound
