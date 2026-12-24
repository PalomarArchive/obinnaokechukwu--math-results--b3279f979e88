module
public import Patience.OrdersRectangleFinalCoreTM2
public import Patience.OrdersRectangleSerialCoreRegisterTM2

/-! # Actual canonical binary to payoff single-tape machine

The complete raw rectangle core runs on the six genuine binary owners.
The serial wrapper physically parses, executes the actual finite mixed
bank program, then serializes its actual selected payoff word. The last
designated tape track is read by a charged fixed-alphabet sweep. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleFinalSerialTM2
open Turing Turing.TM2to1 Function Patience.Orders.Binary Patience.TourBorder
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open RectangleFinalCoreLayout
open RectangleSerialCoreTM2 (outputWord finalStacks totalClockConstant readCfg readMachine ReadCfg)
abbrev Core := RectangleFinalCoreTM2.Phase
abbrev SerialPhase := RectangleSerialCoreTM2.Phase Core Outcome
abbrev SerialAlphabet := RectangleSerialCoreTM2.Alphabet Alphabet
abbrev OutputTape := TapeCfg SerialAlphabet SerialPhase Register

noncomputable def machine (A : ℕ) :=
  RectangleSerialCoreRegTM2.machine rawReg outBank outSymbols rawLayout
    RectangleFinalCoreTM2.start (RectangleFinalCoreTM2.machine A) RectangleFinalCoreTM2.mode

def input (m n rank q i j : ℕ) : OutputTape :=
  RectangleSerialCoreRegTM2.tapeInput (Γ:=Alphabet) (C:=Core) (O:=Outcome) (τ:=Register) m n rank q i j

/-- An exact execution with the finite physical output readout, to be
instantiated by the complete payoff core's polynomial source clock. -/
theorem encoded_trace {A m n rank q i j k T a d : ℕ}
    (o : Outcome) (s : Stacks) (v : Register)
    (hCore : Ticks (TM2.step (RectangleFinalCoreTM2.machine A)) k
      (RectangleFinalCoreTM2.input (RectangleSerialInputTM2.commonWidth m n rank q i j) m n rank q i j)
      ⟨some (.done o),v,s⟩)
    (hk : k≤T) (hd : 1≤d)
    (hT : T≤a*(RectangleSerialInputTM2.commonWidth m n rank q i j+1)^d)
    (hOut : outputWord outBank outSymbols o s=
      bits (RectangleSerialInputTM2.commonWidth m n rank q i j) (rectPayoff A m n rank q i j)) :
    let w := RectangleSerialInputTM2.commonWidth m n rank q i j
    let L := RectangleSerialInputTM2.totalLength m n rank q i j
    let xs := bits w (rectPayoff A m n rank q i j)
    ∃ y : OutputTape,∃ ticks,∃ z : ReadCfg Alphabet,
      ticks+xs.length+2≤totalClockConstant (RectangleFinalCoreTM2.maxCalls A) a*(L+1)^(2*d) ∧
      TrCfg ⟨none,rawReg.put none,finalStacks outBank outSymbols o s⟩ y ∧
      Ticks (TM1.step (tr (machine A))) ticks (input m n rank q i j) y ∧
      (∀ ix : ℕ,(((Tape.move Dir.right)^[ix] y.Tape).head.2 none)=
        (RectangleSerialFieldTM2.serial xs).reverse[ix]?) ∧
      z.l=none ∧ Ticks (TM1.step readMachine) (xs.length+2) (readCfg y.Tape 0) z := by
  intro w L xs
  obtain ⟨y,ticks,z,ht,hy,hY,hCells,hz,hRead⟩ :=
    RectangleSerialCoreRegTM2.encoded_polynomial_one_tape_read rawReg outBank outSymbols rawLayout
      RectangleFinalCoreTM2.start (RectangleFinalCoreTM2.machine A) RectangleFinalCoreTM2.mode
      m n rank q i j k T (RectangleFinalCoreTM2.maxCalls A) a d
      (RectangleFinalCoreTM2.input w m n rank q i j).stk s (.done o) v o
      default_register (RectangleFinalCoreTM2.raw_project ..) (RectangleFinalCoreTM2.raw_frame w m n rank q i j)
      hCore (RectangleFinalCoreTM2.halts A o v s) rfl hk (RectangleFinalCoreTM2.stack_calls A) hd hT
  rw [hOut] at ht hCells hRead
  exact ⟨y,ticks,z,ht,hy,hY,hCells,hz,hRead⟩

def CorrectOutput (A a d m n rank q i j : ℕ) : Prop :=
    let w := RectangleSerialInputTM2.commonWidth m n rank q i j
    let L := RectangleSerialInputTM2.totalLength m n rank q i j
    let xs := bits w (rectPayoff A m n rank q i j)
    ∃ y : OutputTape,∃ ticks,∃ z : ReadCfg Alphabet,
      y.l=none ∧
      ticks+xs.length+2≤totalClockConstant (RectangleFinalCoreTM2.maxCalls A) a*(L+1)^(2*d) ∧
      Ticks (TM1.step (tr (machine A))) ticks (input m n rank q i j) y ∧
      (∀ ix : ℕ,(((Tape.move Dir.right)^[ix] y.Tape).head.2 none)=
        (none :: xs.map some)[ix]?) ∧
      z.l=none ∧ Ticks (TM1.step readMachine) (xs.length+2) (readCfg y.Tape 0) z ∧
      value xs=rectPayoff A m n rank q i j

theorem encoded_polynomial (A a d m n rank q i j : ℕ)
    (hp : 0<rank) (hd : 1≤d)
    (hPoly : ∀ w, RectangleFinalCoreTM2.price A w≤a*(w+1)^d) :
    CorrectOutput A a d m n rank q i j := by
  unfold CorrectOutput
  intro w L xs
  have fit := RectangleSerialInputTM2.all_fit m n rank q i j
  have hm : m<2^w := fit m (by simp)
  have hn : n<2^w := fit n (by simp)
  have hRank : rank<2^w := fit rank (by simp)
  have hQ : q<2^w := fit q (by simp)
  have hi : i<2^w := fit i (by simp)
  have hj : j<2^w := fit j (by simp)
  obtain ⟨k,hk,v,o,s,H,hOut⟩ := RectangleFinalCoreTM2.encoded (A:=A) hm hn hRank hp hQ hi hj
  obtain ⟨y,ticks,z,ht,hy,hY,hCells,hz,hR⟩ := encoded_trace o s v H hk hd (hPoly w) hOut
  have hyhalt : y.l=none := by cases hy; rfl
  have hSer : (RectangleSerialFieldTM2.serial xs).reverse=none::xs.map some := by
    simp [RectangleSerialFieldTM2.serial,←List.map_reverse]
  have hVal : value xs=rectPayoff A m n rank q i j :=
    value_bits (RectanglePayoffHeadTM2.rectPayoff_fits (A:=A) hp hQ (by omega))
  rw [hSer] at hCells
  exact ⟨y,ticks,z,hyhalt,ht,hY,hCells,hz,hR,hVal⟩

end Patience.Orders.Query.RectangleFinalSerialTM2
