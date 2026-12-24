module
public import Patience.OrdersRecipePairConditionalTM2
public import Patience.OrdersRecipeRawGeometryFinite

/-! # Paid classification into the binary bimatrix core and two added actions.
The two real conditional comparisons preserve the core size and address in
their original physical owners. Their flags choose only a finite block tag. -/
@[expose] public section
namespace Patience.Orders.Query.BimatrixClassifyTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join)
open CountedStackCompiler (stackCalls)
abbrev Register := Option Bool
inductive Place | core | one | two deriving DecidableEq, Repr, Fintype
def classify (n i : ℕ) : Place := if i < n then .core else if i=n then .one else .two
inductive Bank | size | index | trial (reverse : Bool) | scratch (b : RecipePairConditionalTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool
inductive Phase | forward (p : RecipePairConditionalTM2.Phase)
  | reverse (ge : Bool) (p : RecipePairConditionalTM2.Phase) | done (c : Place) | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def slot (b : Bool) : RecipePairConditionalTM2.Bank → Bank
  | .left => if b then .size else .index
  | .right => if b then .index else .size
  | .trial => .trial b
  | k => .scratch k
def layout (b : Bool) : Layout RecipePairConditionalTM2.Alphabet Alphabet :=
  ⟨⟨slot b,by intro a c h;cases b <;> cases a <;> cases c <;> simp_all [slot]⟩,fun _ => Equiv.refl Bool⟩
def next : Register → Phase
  | some b => .reverse b (.packet (.left,false)) | none => .invalid
def finish (a : Bool) : Register → Phase
  | some b => .done (if !a then .core else if b then .one else .two) | none => .invalid
def machine : Phase → Stmt
  | .forward p => relocate (layout false) Phase.forward next (RecipePairConditionalTM2.machine p)
  | .reverse b p => relocate (layout true) (Phase.reverse b) (finish b) (RecipePairConditionalTM2.machine p)
  | .done _ | .invalid => .halt

def owned (n i f r : List Bool) : Stacks
  | .size => n | .index => i | .trial false => f | .trial true => r | _ => []
def start (n i : List Bool) (v : Register) : Cfg := ⟨some (.forward (.packet (.left,false))),v,owned n i [] []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | forward p => rw [machine,relocate_calls];exact RecipePairConditionalTM2.stack_calls p
  | reverse b p => rw [machine,relocate_calls];exact RecipePairConditionalTM2.stack_calls p
  | _ => exact Nat.zero_le _
private theorem view (b : Bool) (s : Stacks) (k : RecipePairConditionalTM2.Bank) :
    project (layout b) s k=s (slot b k) := by simp [project,layout]

private theorem framed (b : Bool) {s t : Stacks} {d : RecipePairConditionalTM2.Stacks}
    (hp : project (layout b) s=d) (hv : ∀ k,d k=t (slot b k))
    (hf : ∀ j,(∀ k,j≠slot b k)→s j=t j) : s=t := by
  funext j
  by_cases h : ∃ k,j=slot b k
  · obtain ⟨k,rfl⟩ := h
    have h' := congrFun hp k
    rw [view] at h'
    exact h'.trans (hv k)
  · exact hf j (fun k e => h ⟨k,e⟩)

theorem encoded_classify {w n i : ℕ} (hn : n<2^w) (hi : i<2^w) (v : Register) :
    ∃ k≤42*w+24, Ticks (TM2.step machine) k (start (bits w n) (bits w i) v)
      ⟨some (.done (classify n i)),some (decide (i ≤ n)),owned (bits w n) (bits w i)
        (bits w (if i < n then i else i-n)) (bits w (if n < i then n else n-i))⟩ := by
  let N := bits w n
  let I := bits w i
  let F := bits w (if i < n then i else i-n)
  let R := bits w (if n < i then n else n-i)
  let a := decide (n ≤ i)
  let b := decide (i ≤ n)
  obtain ⟨k,hk,e⟩ := RecipePairConditionalTM2.encoded_conditional hi hn v
  obtain ⟨s,f,hp,hf⟩ := halt_to_next (layout false) Phase.forward next
    RecipePairConditionalTM2.machine machine (fun _ => rfl) e (b := start N I v) (by
      refine ⟨rfl,rfl,?_⟩;funext j;rw [view];cases j <;> rfl)
  have es : s=owned N I F [] := by
    apply framed false hp
    · intro j;cases j <;> rfl
    · intro j hj;rw [hf j hj];cases j <;> first | rfl | (rename_i b;cases b <;> first | rfl | exact False.elim (hj .trial rfl))
  rw [es] at f
  obtain ⟨l,hl,e'⟩ := RecipePairConditionalTM2.encoded_conditional hn hi (some a)
  obtain ⟨t,g,hp',hf'⟩ := halt_to_next (layout true) (Phase.reverse a) (finish a)
    RecipePairConditionalTM2.machine machine (fun _ => rfl) e'
    (b := ⟨some (.reverse a (.packet (.left,false))),some a,owned N I F []⟩) (by
      refine ⟨rfl,rfl,?_⟩;funext j;rw [view];cases j <;> rfl)
  have et : t=owned N I F R := by
    apply framed true hp'
    · intro j;cases j <;> rfl
    · intro j hj;rw [hf' j hj];cases j <;> first | rfl | (rename_i b;cases b <;> first | rfl | exact False.elim (hj .trial rfl))
  rw [et] at g
  have hclass : finish a (some b)=.done (classify n i) := by
    by_cases hi' : i < n
    · simp [finish,classify,a,hi',show ¬n ≤ i by omega]
    · by_cases he : i=n
      · simp [finish,classify,a,b,he]
      · simp [finish,classify,a,b,hi',he,show n ≤ i by omega,show ¬i ≤ n by omega]
  rw [hclass] at g
  exact ⟨k+l,by omega,ticks_join f g⟩

noncomputable section
deriving instance Fintype for Phase
end
end Patience.Orders.Query.BimatrixClassifyTM2
