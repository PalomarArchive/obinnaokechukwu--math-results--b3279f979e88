module
public import Patience.OrdersRectangleSerialPolynomial
public import Patience.OrdersRectangleSerialTapeRead

/-! # Polynomial actual ordinary tape execution and physical readout

Combine the actual compiled machine and the explicitly charged physical
readout on the final tape. The finite designated track provides the
fixed-alphabet decoding. No additional bound on output word length:
the proven core-stack growth supplies it. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleSerialCoreTM2
open Turing Turing.TM2to1 Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open CountedStackCompiler (stackCalls)
variable {B C O : Type} {Γ : B → Type} [DecidableEq B]
variable (outBank : O → B) (outSymbols : ∀ o,Γ (outBank o) ≃ Bool)
variable (e : RawLayout Γ) (start : C) (core : CoreMachine Γ C) (mode : C→Option O)

def totalClockConstant (M a : ℕ) :=
  clockConstant M*(a+1)^2+ a*M+3

theorem encoded_polynomial_one_tape_read
    (m n rank q i j k T M a d : ℕ)
    (s t : CoreStacks Γ) (p : C) (v r : Register) (o : O)
    (hRaw : project e s=(RectangleRawSimpleTM2.rawInput
      (RectangleSerialInputTM2.commonWidth m n rank q i j) m n rank q i j none).stk)
    (hRest : ∀ b, (∀ x,b≠e.slot x) → s b=[])
    (hCore : Ticks (TM2.step core) k ⟨some start,none,s⟩ ⟨some p,v,t⟩)
    (hHalt : TM2.step core ⟨some p,v,t⟩=some ⟨none,r,t⟩)
    (hMode : mode p=some o) (hk : k≤T) (hM : ∀ p,stackCalls (core p)≤M)
    (hd : 1≤d) (hT : T≤a*(RectangleSerialInputTM2.commonWidth m n rank q i j+1)^d) :
    let L := RectangleSerialInputTM2.totalLength m n rank q i j
    let xs := outputWord outBank outSymbols o t
    ∃ y : TapeCfg (Alphabet Γ) (Phase C O) Register,∃ ticks,
    ∃ z : ReadCfg Γ,
      ticks+xs.length+2≤totalClockConstant M a*(L+1)^(2*d) ∧
      TrCfg ⟨none,none,finalStacks outBank outSymbols o t⟩ y ∧
      Ticks (TM1.step (tr (machine outBank outSymbols e start core mode))) ticks
        (tapeInput (Γ:=Γ) (C:=C) (O:=O) m n rank q i j) y ∧
      (∀ i : ℕ,(((Tape.move Dir.right)^[i] y.Tape).head.2 none)=
        (RectangleSerialFieldTM2.serial xs).reverse[i]?) ∧
      z.l=none ∧ Ticks (TM1.step readMachine) (xs.length+2) (readCfg y.Tape 0) z := by
  intro L xs
  let w := RectangleSerialInputTM2.commonWidth m n rank q i j
  obtain ⟨y,ticks,ht,hy,hY⟩ := encoded_full_one_tape outBank outSymbols e start core mode
      w m n rank q i j k T M s t p v r o hRaw hRest hCore hHalt hMode hk hM
  obtain ⟨hCells,z,hz,hz'⟩ := final_tape_read _ y xs hy rfl
  have h1 := tapeClock_polynomial w T M a d hd hT
  have hwL : w≤L := RectangleSerialInputTM2.width_bound ..
  have hsmall : w+1≤(L+1)^(2*d) :=
    (Nat.succ_le_succ hwL).trans (Nat.le_pow (by omega))
  have hpow : (w+1)^d≤(L+1)^(2*d) := by
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ hwL) d).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hbig : (w+1)^(2*d)≤(L+1)^(2*d) :=
    Nat.pow_le_pow_left (Nat.succ_le_succ hwL) _
  have h2 : ticks≤clockConstant M*(a+1)^2*(L+1)^(2*d) :=
    ht.trans (h1.trans (Nat.mul_le_mul_left _ hbig))
  have hS := core_input_bound e w m n rank q i j s hRaw hRest
  have hB := core_size core hCore w M hS hM
  have hlen : xs.length≤w+k*M := by simpa only [xs,outputWord,List.length_map] using hB (outBank o)
  have hk' : k≤a*(L+1)^(2*d) := hk.trans (hT.trans (Nat.mul_le_mul_left _ hpow))
  have hm' := Nat.mul_le_mul_right M hk'
  have hscan : xs.length+2≤(a*M+3)*(L+1)^(2*d) := by
    have hpos : 1≤(L+1)^(2*d) := Nat.one_le_pow _ _ (by omega)
    rw [Nat.add_mul]
    have hm'' : k*M≤a*M*(L+1)^(2*d) := by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hm'
    omega
  refine ⟨y,ticks,z,?_,hy,hY,hCells,hz,hz'⟩
  unfold totalClockConstant
  rw [Nat.add_mul, Nat.add_mul]
  rw [Nat.add_mul] at hscan
  omega

end Patience.Orders.Query.RectangleSerialCoreTM2
