module
public import Patience.OrdersStackLinker

/-! # Serial binary field decoding on actual finite stacks
A field contains its most significant bit first followed by one separator.
The decoder consumes each symbol once and deposits its bits on the designated
word owner, hence in least significant bit first order. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleSerialFieldTM2

open Turing Function
open Patience.Orders.Binary.ConditionalTM2 (Ticks ticks_join ticks_one)
open Patience.Orders.Binary.CountedStackCompiler (stackCalls Bounded)

variable {B : Type} [DecidableEq B]

abbrev Bank (B : Type) := Option B
def Alphabet : Bank B → Type
  | none => Option Bool
  | some _ => Bool
instance (k : Bank B) : Fintype (Alphabet k) := by
  cases k with
  | none => exact (inferInstance : Fintype (Option Bool))
  | some k => exact (inferInstance : Fintype Bool)
instance (k : Bank B) : DecidableEq (Alphabet k) := by
  cases k with
  | none => exact (inferInstance : DecidableEq (Option Bool))
  | some k => exact (inferInstance : DecidableEq Bool)
instance (k : Bank B) : BEq (Alphabet k) := by
  cases k with
  | none => exact (inferInstance : BEq (Option Bool))
  | some k => exact (inferInstance : BEq Bool)
abbrev Stacks (B : Type) := ∀ k : Bank B, List (Alphabet k)
abbrev Register := Option Bool

inductive Phase (B : Type)
  | read (b : B)
  | write (b : B) (x : Bool)
  | next (b : B)
deriving DecidableEq, Fintype
abbrev Stmt (B : Type) := TM2.Stmt (@Alphabet B) (Phase B) Register
abbrev Cfg (B : Type) := TM2.Cfg (@Alphabet B) (Phase B) Register

def machine : Phase B → Stmt B
  | .read b => .pop none (fun _ x => x.join) (.goto (fun
      | none => .next b
      | some x => .write b x))
  | .write b x => .push (some b) (fun _ => x) (.goto (fun _ => .read b))
  | .next _ => .halt

omit [DecidableEq B] in
theorem stack_calls (p : Phase B) : stackCalls (machine p) ≤ 1 := by cases p <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

def serial (xs : List Bool) : List (Option Bool) := xs.reverse.map some ++ [none]

def set (s : Stacks B) (input : List (Option Bool)) (b : B) (out : List Bool) : Stacks B :=
  update (update s none input) (some b) out

@[simp] theorem set_input (s : Stacks B) (xs : List (Option Bool)) (b : B) (out : List Bool) :
    set s xs b out none = xs := by simp [set,Function.update]; rfl
@[simp] theorem set_owner (s : Stacks B) (xs : List (Option Bool)) (b : B) (out : List Bool) :
    set s xs b out (some b) = out := by simp [set,Function.update]; rfl
@[simp] theorem set_two (s : Stacks B) (xs ys : List (Option Bool)) (b : B) (p q : List Bool) :
    set (set s xs b p) ys b q = set s ys b q := by
  funext k
  cases k with
  | none => simp ; rfl
  | some k =>
    by_cases h : k=b
    · subst k; simp ; rfl
    · simp [set,Function.update,h]

theorem consume (b : B) (xs : List Bool) (tail : List (Option Bool))
    (s : Stacks B) (a : List Bool) (v : Register) :
    Ticks (TM2.step machine) (2*xs.length+1)
      ⟨some (.read b),v,set s (xs.map some ++ none::tail) b a⟩
      ⟨some (.next b),none,set s tail b (xs.reverse++a)⟩ := by
  induction xs generalizing s a v with
  | nil =>
    apply ticks_one
    simp only [List.map_nil,List.nil_append,List.reverse_nil,TM2.step,machine,TM2.stepAux,
      set_input,Option.join,Option.bind, List.head?,List.tail]
    congr 1
    congr 1
    funext k
    cases k with
    | none => simp ; rfl
    | some k => simp [set,Function.update]
  | cons x xs ih =>
    let s₀ := set s (xs.map some ++ none::tail) b a
    let s₁ := set s (xs.map some ++ none::tail) b (x::a)
    have hp : TM2.step machine
        ⟨some (.read b),v,set s ((x::xs).map some ++ none::tail) b a⟩ =
        some ⟨some (.write b x),some x,s₀⟩ := by
      simp only [TM2.step,machine,TM2.stepAux,List.map_cons,List.cons_append,set_input,
        Option.join,Option.bind, List.head?,List.tail]
      congr 1
      congr 1
      funext k
      cases k with
      | none => simp [s₀,Function.update] ; rfl
      | some k => simp [s₀,set,Function.update]
    have hq : TM2.step machine ⟨some (.write b x),some x,s₀⟩ =
        some ⟨some (.read b),some x,s₁⟩ := by
      simp only [TM2.step,machine,TM2.stepAux,s₀,set_owner]
      congr 1
      congr 1
      funext k
      cases k with
      | none => simp [s₁,Function.update] ; rfl
      | some k =>
        by_cases h : k=b
        · subst k; simp [s₁] ; rfl
        · simp [s₁,set,Function.update,h]
    have h := ih s (x::a) (some x)
    have ht := ticks_join (ticks_join (ticks_one hp) (ticks_one hq)) h
    simpa [s₁,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_comm,Nat.add_assoc,
      Nat.add_left_comm] using ht

/-- Exact consuming transfer on one word owner; every other owner is unchanged. -/
theorem decode (b : B) (xs : List Bool) (tail : List (Option Bool))
    (s : Stacks B) (v : Register) (he : s (some b)=[]) (hi : s none=serial xs++tail) :
    Ticks (TM2.step machine) (2*xs.length+1)
      ⟨some (.read b),v,s⟩ ⟨some (.next b),none,set s tail b xs⟩ := by
  have h := consume b xs.reverse tail s [] v
  have eq : set s (xs.reverse.map some ++ none::tail) b [] = s := by
    funext k
    cases k with
    | none => simpa [serial] using hi.symm
    | some k =>
      by_cases h : k=b
      · subst k; rw [set_owner]; exact he.symm
      · simp [set,Function.update,h]
  rw [eq] at h
  simpa using h

end Patience.Orders.Query.RectangleSerialFieldTM2
