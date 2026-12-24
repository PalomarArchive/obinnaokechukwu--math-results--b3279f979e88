module
public import Patience.OrdersRecipePhysicalResizeTM2
public import Patience.OrdersRecipeRawGeometryOperandsMachine
public import Patience.OrdersStackLinker

/-! # Physical operand preparation
Bank identities are retained through comparison and resize; a finite flag
selects the size and other owners, without copying either dimension. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeRawGeometryOperandsTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | m | n | r | q | i | j | saveL | saveR | rev | order
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipeLengthTM2.Register
abbrev Stacks := Bank → List Bool

inductive Phase
  | compare (p : PreservedCompareTM2.Phase)
  | resize (b : Bool) (p : RecipePhysicalResizeTM2.Phase)
  | done (b : Bool) | invalid

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def compareSlot : PreservedCompareTM2.Bank → Bank
  | .left => .m | .right => .n | .saveL => .saveL | .saveR => .saveR

def resizeSlot : RecipePhysicalResizeTM2.Bank → Bank
  | .target => .q | .source => .r | .saved => .saveL | .rev => .rev | .output => .order

def compareLayout : Layout PreservedCompareTM2.Alphabet Alphabet :=
  ⟨⟨compareSlot,by intro a b h; cases a <;> cases b <;> simp_all [compareSlot]⟩,fun _ => Equiv.refl Bool⟩

def resizeLayout : Layout RecipePhysicalResizeTM2.Alphabet Alphabet :=
  ⟨⟨resizeSlot,by intro a b h; cases a <;> cases b <;> simp_all [resizeSlot]⟩,fun _ => Equiv.refl Bool⟩

def next : Register → Phase
  | some b => .resize b .target
  | none => .invalid

def machine : Phase → Stmt
  | .compare p => relocate compareLayout Phase.compare next (PreservedCompareTM2.machine p)
  | .resize b p => relocate resizeLayout (Phase.resize b) (fun _ => .done b) (RecipePhysicalResizeTM2.machine p)
  | .done b => .load (fun _ => some b) .halt
  | .invalid => .halt

def owned (m n r q i j o : List Bool) : Stacks
  | .m => m | .n => n | .r => r | .q => q | .i => i | .j => j
  | .order => o | _ => []

def start (m n r q i j : List Bool) (v : Register) : Cfg :=
  ⟨some (.compare (.left false)),v,owned m n r q i j []⟩

def sizeBank (b : Bool) : Bank := if b then .n else .m
def otherBank (b : Bool) : Bank := if b then .m else .n

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | compare p => rw [machine,relocate_calls]; exact PreservedCompareTM2.stack_calls p
  | resize b p => rw [machine,relocate_calls]; exact RecipePhysicalResizeTM2.stack_calls p
  | _ => exact Nat.zero_le _

private theorem compare_project (s : Stacks) (k : PreservedCompareTM2.Bank) :
    project compareLayout s k=s (compareSlot k) := by
  simp [project,compareLayout]

private theorem resize_project (s : Stacks) (k : RecipePhysicalResizeTM2.Bank) :
    project resizeLayout s k=s (resizeSlot k) := by
  simp [project,resizeLayout]

theorem encoded_operands {u w m n r : ℕ} (hm : m<2^u) (hn : n<2^u) (hr : r<2^w)
    (q : List Bool) (hq : q.length=u) (i j : List Bool) (v : Register) :
    ∃ k≤RecipeRawGeometryOperandsMachine.price u w+1, ∃ b : Bool,
    Ticks (TM2.step machine) k (start (bits u m) (bits u n) (bits w r) q i j v)
      ⟨none,some b,owned (bits u m) (bits u n) [] q i j (bits u r)⟩ ∧
    owned (bits u m) (bits u n) [] q i j (bits u r) (sizeBank b)=bits u (min m n) ∧
    owned (bits u m) (bits u n) [] q i j (bits u r) (otherBank b)=bits u (max m n) := by
  let x := bits u m
  let y := bits u n
  let z := bits w r
  let b := (conditional u m n).1.2
  obtain ⟨k,hk,hc⟩ := PreservedCompareTM2.encoded_compare u m n v
  obtain ⟨s,hs,hp,hf⟩ := halt_to_next compareLayout Phase.compare next
    PreservedCompareTM2.machine machine (fun _ => rfl) hc
    (b := start x y z q i j v) (by
      refine ⟨rfl,rfl,?_⟩
      funext a; cases a <;> simp [start,compare_project,compareSlot,owned,PreservedCompareTM2.active,
        PreservedCompareTM2.bank,PreservedCompareMachine.start,x,y])
  have es : s=owned x y z q i j [] := by
    funext a
    cases a
    · simpa only [compare_project,compareSlot,PreservedCompareTM2.bank,owned,x] using congrFun hp .left
    · simpa only [compare_project,compareSlot,PreservedCompareTM2.bank,owned,y] using congrFun hp .right
    · exact hf .r (by intro k; cases k <;> decide)
    · exact hf .q (by intro k; cases k <;> decide)
    · exact hf .i (by intro k; cases k <;> decide)
    · exact hf .j (by intro k; cases k <;> decide)
    · simpa only [compare_project,compareSlot,PreservedCompareTM2.bank,owned] using congrFun hp .saveL
    · simpa only [compare_project,compareSlot,PreservedCompareTM2.bank,owned] using congrFun hp .saveR
    · exact hf .rev (by intro k; cases k <;> decide)
    · exact hf .order (by intro k; cases k <;> decide)
  rw [es] at hs
  obtain ⟨l,hl,v',hc'⟩ := RecipePhysicalResizeTM2.encoded_resize q hq hr (some b)
  obtain ⟨t,ht,hp',hf'⟩ := halt_to_next resizeLayout (Phase.resize b) (fun _ => .done b)
    RecipePhysicalResizeTM2.machine machine (fun _ => rfl) hc'
    (b := ⟨some (.resize b .target),some b,owned x y z q i j []⟩) (by
      refine ⟨rfl,rfl,?_⟩
      funext a; cases a <;> simp [resize_project,resizeSlot,owned,RecipePhysicalResizeTM2.active,
        RecipePhysicalResizeTM2.bank,RecipePhysicalResize.start,z])
  have et : t=owned x y [] q i j (bits u r) := by
    funext a
    cases a
    · exact hf' .m (by intro k; cases k <;> decide)
    · exact hf' .n (by intro k; cases k <;> decide)
    · simpa only [resize_project,resizeSlot,RecipePhysicalResizeTM2.bank,owned] using congrFun hp' .source
    · simpa only [resize_project,resizeSlot,RecipePhysicalResizeTM2.bank,owned] using congrFun hp' .target
    · exact hf' .i (by intro k; cases k <;> decide)
    · exact hf' .j (by intro k; cases k <;> decide)
    · simpa only [resize_project,resizeSlot,RecipePhysicalResizeTM2.bank,owned] using congrFun hp' .saved
    · exact hf' .saveR (by intro k; cases k <;> decide)
    · simpa only [resize_project,resizeSlot,RecipePhysicalResizeTM2.bank,owned] using congrFun hp' .rev
    · simpa only [resize_project,resizeSlot,RecipePhysicalResizeTM2.bank,owned] using congrFun hp' .output
  rw [et] at ht
  refine ⟨k+l+1,by unfold RecipeRawGeometryOperandsMachine.price; omega,b,?_,?_,?_⟩
  · exact ticks_join (ticks_join hs ht) (ticks_one rfl)
  · by_cases h : n≤m
    · simp [b,conditional_spec hm hn,h,sizeBank,owned]
    · have hh : m≤n := by omega
      simp [b,conditional_spec hm hn,h,sizeBank,owned,min_eq_left hh]
  · by_cases h : n≤m
    · simp [b,conditional_spec hm hn,h,otherBank,owned]
    · have hh : m≤n := by omega
      simp [b,conditional_spec hm hn,h,otherBank,owned,max_eq_right hh]

end Patience.Orders.Query.RecipeRawGeometryOperandsTM2
