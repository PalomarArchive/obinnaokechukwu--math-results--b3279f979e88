module
public import Patience.OrdersChosenEntryCoreTM2
public import Patience.OrdersChosenEntryWidth
public import Patience.OrdersRectangleSerialCoreRegisterTM2

/-! # Actual canonical binary cap, selected order, and addressed Hadamard bit

The existing six-field finite parser is used with tuple (R,0,0,0,i,j).
The three literal-zero padding fields are part of the exact physical
input; they are neither arbitrary arithmetic inputs nor uncharged
state resets. The proved canonical length is O(log R) for valid indices.
The physical output is the genuine computed sign followed by the
canonical little-endian selected order, read from the actual ordinary
single tape. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenEntrySerialTM2
open Turing Turing.TM2to1 Function Patience.Orders.Binary
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open ChosenEntryCoreTM2 (Bank Alphabet Register Stacks rawReg rawLayout outBank outSymbols default_register)
open RectangleSerialCoreTM2 (outputWord finalStacks totalClockConstant readCfg readMachine ReadCfg)
abbrev Core := ChosenEntryCoreTM2.Phase
abbrev SerialPhase := RectangleSerialCoreTM2.Phase Core Unit
abbrev SerialAlphabet := RectangleSerialCoreTM2.Alphabet Alphabet
abbrev OutputTape := TapeCfg SerialAlphabet SerialPhase Register

noncomputable def machine (A : ℕ) :=
  RectangleSerialCoreRegTM2.machine rawReg outBank outSymbols rawLayout
    ChosenEntryCoreTM2.start (ChosenEntryCoreTM2.machine A) ChosenEntryCoreTM2.mode

def input (R i j : ℕ) : OutputTape :=
  RectangleSerialCoreRegTM2.tapeInput (Γ:=Alphabet) (C:=Core) (O:=Unit) (τ:=Register) R 0 0 0 i j

def resultBits (A R i j : ℕ) : List Bool :=
  let r := width (recipe A R)
  oracle (recipe A R) i j :: bits (inputLength r) r

def CorrectOutput (A a d R i j : ℕ) : Prop :=
  let r := width (recipe A R)
  let xs := resultBits A R i j
  ∃ y : OutputTape,∃ ticks,∃ z : ReadCfg Alphabet,
    y.l=none ∧
    ticks+xs.length+2≤(totalClockConstant (ChosenEntryCoreTM2.maxCalls A) a*6^(2*d))*(inputLength R+1)^(2*d) ∧
    Ticks (TM1.step (tr (machine A))) ticks (input R i j) y ∧
    (∀ ix : ℕ,(((Tape.move Dir.right)^[ix] y.Tape).head.2 none)=(none::xs.map some)[ix]?) ∧
    z.l=none ∧ Ticks (TM1.step readMachine) (xs.length+2) (readCfg y.Tape 0) z ∧
    xs.head?=some (oracle (recipe A R) i j) ∧ value xs.tail=r ∧ r≤R

theorem encoded_trace {A a d R i j k T : ℕ} (s : Stacks) (v : Register)
    (hR : 0<R) (hi : i≤R) (hj : j≤R)
    (hCore : Ticks (TM2.step (ChosenEntryCoreTM2.machine A)) k
      (ChosenEntryCoreTM2.input (RectangleSerialInputTM2.commonWidth R 0 0 0 i j) R i j)
      ⟨some .done,v,s⟩)
    (hk : k≤T) (hd : 1≤d)
    (hT : T≤a*(RectangleSerialInputTM2.commonWidth R 0 0 0 i j+1)^d)
    (hOut : outputWord outBank outSymbols () s=resultBits A R i j) :
    CorrectOutput A a d R i j := by
  unfold CorrectOutput
  intro r xs
  let w := RectangleSerialInputTM2.commonWidth R 0 0 0 i j
  obtain ⟨y,ticks,z,ht,hy,hY,hCells,hz,hRead⟩ :=
    RectangleSerialCoreRegTM2.encoded_polynomial_one_tape_read rawReg outBank outSymbols rawLayout
      ChosenEntryCoreTM2.start (ChosenEntryCoreTM2.machine A) ChosenEntryCoreTM2.mode
      R 0 0 0 i j k T (ChosenEntryCoreTM2.maxCalls A) a d
      (ChosenEntryCoreTM2.input w R i j).stk s .done v ()
      default_register (ChosenEntryCoreTM2.raw_project w R i j) (ChosenEntryCoreTM2.raw_frame w R i j)
      hCore (ChosenEntryCoreTM2.halts A v s) rfl hk (ChosenEntryCoreTM2.stack_calls A) hd hT
  rw [hOut] at ht hCells hRead
  have hyhalt : y.l=none := by cases hy; rfl
  have hSer : (RectangleSerialFieldTM2.serial xs).reverse=none::xs.map some := by
    simp [RectangleSerialFieldTM2.serial,←List.map_reverse]
  rw [hSer] at hCells
  have hValue : value xs.tail=r := by
    change value (bits (inputLength r) r)=r
    exact value_bits (Nat.lt_pow_succ_log_self (by decide : 1<2) r)
  exact ⟨y,ticks,z,hyhalt,ht.trans (direct_clock hi hj),hY,hCells,hz,hRead,rfl,hValue,recipe_fits A R hR⟩

theorem encoded_polynomial (A a d R i j : ℕ) (hR : 0<R)
    (hi : i<width (recipe A R)) (hj : j<width (recipe A R)) (hd : 1≤d)
    (hPoly : ∀ u,ChosenEntryCoreTM2.price A u≤a*(u+1)^d) :
    CorrectOutput A a d R i j := by
  let w := RectangleSerialInputTM2.commonWidth R 0 0 0 i j
  have hU : R<2^w := RectangleSerialInputTM2.all_fit R 0 0 0 i j R (by simp)
  have hfit := recipe_fits A R hR
  have hiR : i≤R := hi.le.trans hfit
  have hjR : j≤R := hj.le.trans hfit
  obtain ⟨k,hk,v,s,H,ho⟩ := ChosenEntryCoreTM2.encoded (A:=A) hR hU hi hj
  have hOut : outputWord outBank outSymbols () s=resultBits A R i j :=
    (ChosenEntryCoreTM2.output_word s).trans ho
  exact encoded_trace s v hR hiR hjR H hk hd (hPoly w) hOut

/-- The precise selected sign array is Hadamard and normalized. This
identifies the *computed* sign oracle with the actual matrix in the
available-orders construction, rather than a separate existence witness. -/
def selectedMatrix (A R : ℕ) : Matrix (Fin (width (recipe A R))) (Fin (width (recipe A R))) ℤ :=
  fun i j=>sign (oracle (recipe A R) i.val j.val)

theorem selected_matrix_good (A R : ℕ) : Matrix.IsHadamard (selectedMatrix A R) := by
  have h : selectedMatrix A R=(fun i j=>sign (tensor (recipe A R) i j)) := by
    ext i j
    exact congrArg sign (oracle_on (recipe A R) i j)
  rw [h]
  exact tensor_good (recipe A R)

theorem selected_matrix_axes (A R : ℕ) (i j : Fin (width (recipe A R)))
    (h : i.val=0 ∨ j.val=0) : selectedMatrix A R i j=1 := by
  rw [selectedMatrix,oracle_on,tensor_axes _ _ _ h]
  rfl

end Patience.Orders.Query.ChosenEntrySerialTM2
