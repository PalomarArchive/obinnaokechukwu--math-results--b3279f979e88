module
public import Patience.OrdersBimatrixEntryTM2
public import Patience.OrdersChosenEntryWidth
public import Patience.OrdersFinalClockPolynomial
public import Patience.OrdersRectangleSerialCoreRegisterTM2

/-! # Actual canonical binary bimatrix payoff readout
The finite side parameter selects row or column payoff. The external
three integers use the existing canonical six-field parser with exactly
three literal zero fields. The selected physical Boolean word is
serialized on the actual output track, and read by a charged sweep. -/
@[expose] public section
namespace Patience.Orders.Query.BimatrixEntrySerialTM2
open Turing Turing.TM2to1 Function Patience.Orders.Binary
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open BimatrixEntryTM2 (Bank Alphabet Stacks rawLayout outBank outSymbols)
open RectangleFinalCoreLayout (Register rawReg default_register)
open RectangleSerialCoreTM2 (outputWord finalStacks totalClockConstant readCfg readMachine ReadCfg)
abbrev Core := BimatrixEntryTM2.Phase
abbrev SerialPhase := RectangleSerialCoreTM2.Phase Core Unit
abbrev SerialAlphabet := RectangleSerialCoreTM2.Alphabet Alphabet
abbrev OutputTape := TapeCfg SerialAlphabet SerialPhase Register

noncomputable def machine (A : ℕ) (side : Bool) :=
  RectangleSerialCoreRegTM2.machine rawReg outBank outSymbols rawLayout
    BimatrixEntryTM2.start (BimatrixEntryTM2.machine A side) BimatrixEntryTM2.mode

def input (N i j : ℕ) : OutputTape :=
  RectangleSerialCoreRegTM2.tapeInput (Γ:=Alphabet) (C:=Core) (O:=Unit) (τ:=Register) N 0 0 0 i j

def CorrectOutput (A : ℕ) (side : Bool) (a d N i j pay : ℕ) : Prop :=
  let xs := bits (RectangleSerialInputTM2.commonWidth N 0 0 0 i j) pay
  ∃ y : OutputTape,∃ ticks,∃ z : ReadCfg Alphabet,
    y.l=none ∧
    ticks+xs.length+2≤(totalClockConstant (BimatrixEntryTM2.maxCalls A) a*6^(2*d))*(inputLength N+1)^(2*d) ∧
    Ticks (TM1.step (tr (machine A side))) ticks (input N i j) y ∧
    (∀ ix : ℕ,(((Tape.move Dir.right)^[ix] y.Tape).head.2 none)=(none::xs.map some)[ix]?) ∧
    z.l=none ∧ Ticks (TM1.step readMachine) (xs.length+2) (readCfg y.Tape 0) z ∧
    value xs=pay

theorem encoded_trace {A a d N i j k T pay : ℕ} {side : Bool} (s : Stacks) (v : Register)
    (hi : i≤N) (hj : j≤N) (hp : pay<2^(RectangleSerialInputTM2.commonWidth N 0 0 0 i j))
    (hCore : Ticks (TM2.step (BimatrixEntryTM2.machine A side)) k
      (BimatrixEntryTM2.input (RectangleSerialInputTM2.commonWidth N 0 0 0 i j) N i j)
      ⟨some .done,v,s⟩)
    (hk : k≤T) (hd : 1≤d)
    (hT : T≤a*(RectangleSerialInputTM2.commonWidth N 0 0 0 i j+1)^d)
    (hOut : outputWord outBank outSymbols () s=bits (RectangleSerialInputTM2.commonWidth N 0 0 0 i j) pay) :
    CorrectOutput A side a d N i j pay := by
  unfold CorrectOutput
  intro xs
  let w := RectangleSerialInputTM2.commonWidth N 0 0 0 i j
  obtain ⟨y,ticks,z,ht,hy,hY,hCells,hz,hRead⟩ :=
    RectangleSerialCoreRegTM2.encoded_polynomial_one_tape_read rawReg outBank outSymbols rawLayout
      BimatrixEntryTM2.start (BimatrixEntryTM2.machine A side) BimatrixEntryTM2.mode
      N 0 0 0 i j k T (BimatrixEntryTM2.maxCalls A) a d
      (BimatrixEntryTM2.input w N i j).stk s .done v ()
      default_register (BimatrixEntryTM2.raw_project w N i j) (BimatrixEntryTM2.raw_frame w N i j)
      hCore (BimatrixEntryTM2.halts A side s v) rfl hk (BimatrixEntryTM2.stack_calls A side) hd hT
  rw [hOut] at ht hCells hRead
  have hyhalt : y.l=none := by cases hy; rfl
  have hSer : (RectangleSerialFieldTM2.serial xs).reverse=none::xs.map some := by
    simp [RectangleSerialFieldTM2.serial,←List.map_reverse]
  rw [hSer] at hCells
  exact ⟨y,ticks,z,hyhalt,ht.trans (ChosenEntrySerialTM2.direct_clock hi hj),hY,hCells,hz,hRead,value_bits hp⟩


theorem core_binary (A n i j : ℕ) : rectPayoff A n n 1 1 i j≤1 := by
  by_cases hi : i<n
  · by_cases hj : j<n
    · by_cases hL : 23≤n-1+1
      · rw [RectanglePayoffHeadTM2.large_rectPayoff (A := A) (m:=n) (n:=n) (rank:=1) (q := 1) (i:=i) (j:=j)
          (by decide : 0<1) (by simpa using hi) (by simpa using hj) (by simpa using hL)]
        exact (RectanglePayoffHeadTM2.entry_le _ _ _ _).trans (by decide)
      · simp only [rectPayoff,min_self,hi,hj,ite_true]
        rw [small_square _ _ _ _ _ _ (by omega)]
        split <;> omega
    · simp [rectPayoff,hi,hj]
  · simp [rectPayoff,hi]

theorem source_binary (A N : ℕ) (side : Bool) (i j : ℕ) :
    BimatrixEntryTM2.sourceEntry A N side i j≤1 := by
  cases h₁ : BimatrixClassifyTM2.classify (N-2) i <;>
    cases h₂ : BimatrixClassifyTM2.classify (N-2) j <;>
    cases side <;> simp [BimatrixEntryTM2.sourceEntry,h₁,h₂,BimatrixEntryTM2.auxBit]
  exact core_binary _ _ _ _

def actionIndex {n : ℕ} : Fin n ⊕ Bool → ℕ
  | .inl i => i.val
  | .inr false => n
  | .inr true => n+1

theorem actionIndex_lt {n : ℕ} (i : Fin n ⊕ Bool) : actionIndex i<n+2 := by
  rcases i with (i|i)
  · exact i.isLt.trans (by omega)
  · cases i <;> simp [actionIndex]

theorem actionIndex_bijective (n : ℕ) :
    Function.Bijective (fun i : Fin n ⊕ Bool => (⟨actionIndex i,actionIndex_lt i⟩ : Fin (n+2))) := by
  constructor
  · intro a b h
    have h' := congrArg Fin.val h
    rcases a with (a|a) <;> rcases b with (b|b)
    · exact congrArg Sum.inl (Fin.ext h')
    · cases b <;> simp [actionIndex] at h' <;> have := a.isLt <;> omega
    · cases a <;> simp [actionIndex] at h' <;> have := b.isLt <;> omega
    · cases a <;> cases b <;> simp [actionIndex] at h' <;> rfl
  · intro j
    by_cases h : j.val<n
    · exact ⟨.inl ⟨j.val,h⟩,rfl⟩
    · by_cases e : j.val=n
      · exact ⟨.inr false,Fin.ext e.symm⟩
      · exact ⟨.inr true,Fin.ext (by change n+1=j.val;have := j.isLt;omega)⟩

/-- Identification with the printed block matrices, not a separate
existential binary game: the inner core is the exact rectangle oracle. -/
theorem row_entry (A n : ℕ) (i j : Fin n ⊕ Bool) :
    (BimatrixEntryTM2.sourceEntry A (n+2) false (actionIndex i) (actionIndex j):ℝ)=
      Patience.Bimatrix.rowPay (squareMatrix A n 1 1) i j := by
  rcases i with (i|b) <;> rcases j with (j|c)
  · simp [BimatrixEntryTM2.sourceEntry,actionIndex,BimatrixClassifyTM2.classify,i.isLt,j.isLt,
      Patience.Bimatrix.rowPay,squareMatrix,rectPayoff]
  · cases c <;> simp [BimatrixEntryTM2.sourceEntry,actionIndex,BimatrixClassifyTM2.classify,i.isLt,
      BimatrixEntryTM2.auxBit,Patience.Bimatrix.rowPay]
  · cases b <;> simp [BimatrixEntryTM2.sourceEntry,actionIndex,BimatrixClassifyTM2.classify,j.isLt,
      BimatrixEntryTM2.auxBit,Patience.Bimatrix.rowPay]
  · cases b <;> cases c <;> simp [BimatrixEntryTM2.sourceEntry,actionIndex,BimatrixClassifyTM2.classify,
      BimatrixEntryTM2.auxBit,Patience.Bimatrix.rowPay]

theorem col_entry (A n : ℕ) (i j : Fin n ⊕ Bool) :
    (BimatrixEntryTM2.sourceEntry A (n+2) true (actionIndex i) (actionIndex j):ℝ)=
      Patience.Bimatrix.colPay (squareMatrix A n 1 1) i j := by
  rcases i with (i|b) <;> rcases j with (j|c)
  · have h : squarePayoff A n 1 1 i j≤1 := by
      simpa [rectPayoff,i.isLt,j.isLt] using core_binary A n i j
    simp [BimatrixEntryTM2.sourceEntry,actionIndex,BimatrixClassifyTM2.classify,i.isLt,j.isLt,
      Patience.Bimatrix.colPay,squareMatrix,rectPayoff,Nat.cast_sub h]
  · cases c <;> simp [BimatrixEntryTM2.sourceEntry,actionIndex,BimatrixClassifyTM2.classify,i.isLt,
      BimatrixEntryTM2.auxBit,Patience.Bimatrix.colPay]
  · cases b <;> simp [BimatrixEntryTM2.sourceEntry,actionIndex,BimatrixClassifyTM2.classify,j.isLt,
      BimatrixEntryTM2.auxBit,Patience.Bimatrix.colPay]
  · cases b <;> cases c <;> simp [BimatrixEntryTM2.sourceEntry,actionIndex,BimatrixClassifyTM2.classify,
      BimatrixEntryTM2.auxBit,Patience.Bimatrix.colPay]

theorem price_polynomial (A : ℕ) : FinalClockPolynomial.Bounded (BimatrixEntryTM2.price A) := by
  unfold BimatrixEntryTM2.price RectangleFinalCoreTM2.price
  exact FinalClockPolynomial.add
    (FinalClockPolynomial.add (FinalClockPolynomial.core_exact A)
      (FinalClockPolynomial.mul (FinalClockPolynomial.const 140) FinalClockPolynomial.identity))
    (FinalClockPolynomial.const 86)

theorem encoded_polynomial (A a d N i j : ℕ) (side : Bool) (hN : 2≤N)
    (hi : i<N) (hj : j<N) (hd : 1≤d)
    (hPoly : ∀ w,BimatrixEntryTM2.price A w≤a*(w+1)^d) :
    CorrectOutput A side a d N i j (BimatrixEntryTM2.sourceEntry A N side i j) := by
  let w := RectangleSerialInputTM2.commonWidth N 0 0 0 i j
  have hU : N<2^w := RectangleSerialInputTM2.all_fit N 0 0 0 i j N (by simp)
  obtain ⟨k,hk,v,s,H,hOut⟩ := BimatrixEntryTM2.encoded (A:=A) side hU hN hi hj
  have hWord : outputWord outBank outSymbols () s=bits w (BimatrixEntryTM2.sourceEntry A N side i j) := by
    change List.map id (s .result)=_
    rwa [List.map_id]
  have hFit := (source_binary A N side i j).trans_lt (show 1<2^w by omega)
  exact encoded_trace s v hi.le hj.le hFit H hk hd (hPoly w) hWord

end Patience.Orders.Query.BimatrixEntrySerialTM2
