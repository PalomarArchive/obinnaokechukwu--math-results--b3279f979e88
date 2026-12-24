module
public import Patience.OrdersRecipeRawNumberedGeometryTM2

/-! # Finite controls and literal standard single-tape geometry clock. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeRawGeometryFinite
open Patience.Orders.Binary Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler (Bounded)
open CountedTapeShuttle (TapeCfg)

noncomputable section

local instance : Fintype PreservedCompareMachine.Phase := Fintype.ofFinite _
local instance : Fintype RecipePhysicalResize.Phase := Fintype.ofFinite _
local instance : Fintype SpanWordTransformMachine.Phase := Fintype.ofFinite _
local instance : Fintype SpanPacketMachine.Phase := Fintype.ofFinite _
local instance : Fintype SqrtSquareWireMachine.Phase := Fintype.ofFinite _
local instance : Fintype MultiplicationMachine.Phase := Fintype.ofFinite _
local instance : Fintype ConditionalMachine.Control := Fintype.ofFinite _
local instance : Fintype DivisionMachine.Phase := Fintype.ofFinite _
local instance : Fintype TensorRemainderMachine.Phase := Fintype.ofFinite _

deriving instance Fintype for RecipeRawGeometryOperandsTM2.Phase
deriving instance Fintype for RecipeGeometryShapeCopiesTM2.Phase
deriving instance Fintype for RecipeBinaryPairArithmeticTM2.Phase
deriving instance Fintype for RecipeSquareShapeTM2.Phase
deriving instance Fintype for RecipePairConditionalTM2.Phase
deriving instance Fintype for RecipeGridAddressTM2.Phase
deriving instance Fintype for RecipeLabelTM2.Phase
deriving instance Fintype for RecipeNumberedGeometryTM2.Phase
deriving instance Fintype for RecipeRawNumberedGeometryTM2.Phase

open RecipeRawNumberedGeometryTM2 in
theorem initial_bound (u w m n r i j : ℕ) (q : List Bool) (hq : q.length=u) (v : Register) :
    Bounded (start (bits u m) (bits u n) (bits w r) q (bits u i) (bits u j) v).stk (max u w) := by
  intro b
  cases b with
  | raw k =>
    cases k <;> simp only [start,RecipeRawGeometryOperandsTM2.owned,bits_length,hq,List.length_nil]
    all_goals first | exact Nat.le_max_left _ _ | exact Nat.le_max_right _ _
  | numbered k => exact Nat.zero_le _

open RecipeRawNumberedGeometryTM2 in
theorem encoded_game_input_tape {u w m n r : ℕ} (hm : m<2^u) (hn : n<2^u) (hrw : r<2^w)
    (hr : 0<r) (hf : r*r+r+3≤min m n) (q : List Bool) (hq : q.length=u)
    (i j : Fin (min m n)) (v : Register)
    (t : TapeCfg Alphabet Phase Register)
    (ht : TrCfg (start (bits u m) (bits u n) (bits w r) q (bits u i) (bits u j) v) t) :
    let N := min m n
    let p := RecipeNumberedGeometryMachine.pads N r
    let C := RecipeRawGeometryOperandsMachine.price u w+RecipeNumberedGeometryMachine.price u+3
    ∃ t' : TapeCfg Alphabet Phase Register, ∃ k≤C*(2*(max u w+C)+4),
      ∃ z flag a b s,
      TrCfg (⟨some (.number flag (.done a b)),z,s⟩ : Cfg) t' ∧
      Ticks (TM1.step (tr machine)) k t t' ∧
      s (.raw .order)=bits u r ∧ s (.raw .q)=q ∧
      s (.raw (RecipeRawGeometryOperandsTM2.otherBank flag))=bits u (max m n) ∧
      rowAction flag a s=RecipeLabelMachine.encode u (rawAction ((actionIndex (r-1) p).symm
        (i.cast (RecipeNumberedGeometryMachine.exact_size hr hf).symm))) ∧
      colAction flag b s=RecipeLabelMachine.encode u (rawAction ((actionIndex (r-1) p).symm
        (j.cast (RecipeNumberedGeometryMachine.exact_size hr hf).symm))) := by
  intro N p C
  obtain ⟨l,hl,z,f,a,b,s,h,ho,hq',hm',ha,hb⟩ := encoded_game_input hm hn hrw hr hf q hq i j v
  obtain ⟨t',k,hk,he,hex⟩ := CountedStackCompiler.translate_run machine h ht (max u w) 1
    (initial_bound u w m n r i j q hq v) stack_calls
  have hC : l≤C := hl
  have hbnd : 1+1*(2*(max u w+l*1)+3)≤2*(max u w+C)+4 := by omega
  exact ⟨t',k,hk.trans (Nat.mul_le_mul hC hbnd),z,f,a,b,s,he,hex,ho,hq',hm',ha,hb⟩


end

end Patience.Orders.Query.RecipeRawGeometryFinite
