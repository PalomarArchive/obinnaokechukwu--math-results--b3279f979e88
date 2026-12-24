module
public import Patience.OrdersFullFieldCleanPolynomial

/-! Actual finite standard FullField evaluator and alternate physical
cleanup controller, with the ordinary Mathlib one-tape compiler
clock. The operand and output owners are those of the exact linked
machine, not a surrogate encoding. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.FullFieldTM2
open Turing Patience.Orders.Binary
instance phaseInitial : Inhabited Phase := ⟨FullFieldMachine.control (FullFieldMachine.start [] none none)⟩
set_option synthInstance.maxSize 4096 in
noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase
theorem phase_finite : Finite Phase := inferInstance
theorem bank_finite : Finite Bank := inferInstance
end Patience.Orders.FieldSearch.FullFieldTM2

namespace Patience.Orders.FieldSearch.FullFieldCleanTM2
open Turing Turing.TM2to1 Patience.Orders.Binary
open CountedTapeShuttle CountedStackCompiler ConditionalTM2
theorem phase_finite : Finite Phase := inferInstance
theorem bank_finite : Finite Bank := inferInstance

theorem initial_bound (a : ℕ) (x y : Option (Word a)) (v : Register) :
    Bounded (input (List.replicate a ()) (x.map TernaryIterator.encode)
      (y.map TernaryIterator.encode) v).stk a := FullFieldTM2.initial_bound a x y v

noncomputable def tapePolynomial (a : ℕ) :=
  price a*(1+4*(2*(a+price a*4)+3))

/-- Actual standard TM1 execution on the translated prepared input (not
a serial parser claim), with literal result and physically cleared
owned banks. The same actual cardinal polynomial width-clock is
obtained by substituting the verified source field price. -/
theorem encoded_clean_one_tape (a : ℕ) (x y : Option (Word a)) (v : Register)
    (t : TapeCfg Alphabet Phase Register)
    (ht : TrCfg (input (List.replicate a ()) (x.map TernaryIterator.encode)
      (y.map TernaryIterator.encode) v) t) :
    let xs := x.map TernaryIterator.encode
    let ys := y.map TernaryIterator.encode
    ∃ z : TapeCfg Alphabet Phase Register, ∃ k≤tapePolynomial a, ∃ u : Register, ∃ s : Stacks,
      Ticks (TM1.step (tr machine)) k t z ∧ TrCfg ⟨some finish,u,s⟩ z ∧
      s FullFieldTM2.leftBank=xs.getD [] ∧ s FullFieldTM2.rightBank=ys.getD [] ∧
      s .out=[(Gates.fullField a x y).1] ∧
      (∀ b, b≠FullFieldTM2.leftBank → b≠FullFieldTM2.rightBank → b≠FullFieldTM2.Bank.out → s b=[]) := by
  obtain ⟨n,hn,u,s,h,hL,hR,hO,hE⟩ := encoded_clean a x y v
  obtain ⟨z,k,hk,hz,hT⟩ := translate_run machine h ht a 4 (initial_bound a x y v) stack_calls
  refine ⟨z,k,?_,u,s,hT,hz,hL,hR,hO,hE⟩
  apply hk.trans
  unfold tapePolynomial
  gcongr

end Patience.Orders.FieldSearch.FullFieldCleanTM2
