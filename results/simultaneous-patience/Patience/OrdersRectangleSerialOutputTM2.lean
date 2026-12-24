module
public import Patience.OrdersRectangleSerialFieldTM2

/-! # Physical terminal payoff word encoding
Any selected actual word owner is consumed into the empty serial bank.
The payoff appears MSB first followed by one separator; all other owners
are held exactly. No uncharged copy or arithmetic is contained in a label. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleSerialOutputTM2

open Turing Function Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls Bounded)
open RectangleSerialFieldTM2 (serial set)
variable {B : Type} [DecidableEq B]
abbrev Bank (B : Type) := RectangleSerialFieldTM2.Bank B
abbrev Alphabet := @RectangleSerialFieldTM2.Alphabet
abbrev Stacks (B : Type) := RectangleSerialFieldTM2.Stacks B
abbrev Register := Option Bool

inductive Phase (B : Type)
  | seed (b : B)
  | read (b : B)
  | write (b : B) (x : Bool)
  | done
deriving DecidableEq,Fintype
abbrev Cfg (B : Type) := TM2.Cfg (@Alphabet B) (Phase B) Register
abbrev Stmt (B : Type) := TM2.Stmt (@Alphabet B) (Phase B) Register

def machine : Phase B → Stmt B
  | .seed b => .push none (fun _ => none) (.goto (fun _ => .read b))
  | .read b => .pop (some b) (fun _ x => x) (.goto (fun
      | none => .done
      | some x => .write b x))
  | .write b x => .push none (fun _ => some x) (.goto (fun _ => .read b))
  | .done => .halt

omit [DecidableEq B] in
theorem stack_calls (p : Phase B) : stackCalls (machine p)≤1 := by
  cases p <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

theorem consume (b : B) (xs : List Bool) (acc : List (Option Bool))
    (s : Stacks B) (v : Register) :
    Ticks (TM2.step machine) (2*xs.length+1)
      ⟨some (.read b),v,set s acc b xs⟩
      ⟨some .done,none,set s (xs.reverse.map some++acc) b []⟩ := by
  induction xs generalizing acc s v with
  | nil =>
    apply ticks_one
    simp only [TM2.step,machine,TM2.stepAux,RectangleSerialFieldTM2.set_owner,
      List.reverse_nil,List.map_nil,List.nil_append]
    congr 1
    congr 1
    funext k
    cases k with
    | none => simp [Function.update]; rfl
    | some k =>
      by_cases h : k=b
      · subst k; simp [Function.update]; rfl
      · simp [RectangleSerialFieldTM2.set,Function.update,h]
  | cons x xs ih =>
    let s₀ := set s acc b xs
    let s₁ := set s (some x::acc) b xs
    have hp : TM2.step machine ⟨some (.read b),v,set s acc b (x::xs)⟩ =
        some ⟨some (.write b x),some x,s₀⟩ := by
      simp only [TM2.step,machine,TM2.stepAux,RectangleSerialFieldTM2.set_owner]
      congr 1
      congr 1
      funext k
      cases k with
      | none => simp [s₀,Function.update]; rfl
      | some k =>
        by_cases h : k=b
        · subst k; simp [s₀,Function.update]; rfl
        · simp [s₀,RectangleSerialFieldTM2.set,Function.update,h]
    have hq : TM2.step machine ⟨some (.write b x),some x,s₀⟩ =
        some ⟨some (.read b),some x,s₁⟩ := by
      simp only [TM2.step,machine,TM2.stepAux,s₀,RectangleSerialFieldTM2.set_input]
      congr 1
      congr 1
      funext k
      cases k with
      | none => simp [s₁,Function.update]; rfl
      | some k => simp [s₁,RectangleSerialFieldTM2.set,Function.update]
    have h := ih (some x::acc) s (some x)
    have ht := ticks_join (ticks_join (ticks_one hp) (ticks_one hq)) h
    simpa [s₁,List.reverse_cons,List.map_append,List.append_assoc,Nat.mul_succ,
      Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using ht

/-- Exact output transfer into the serial bank, from any selected input or
computed payoff owner; the selected owner is empty at the end. -/
theorem encode (b : B) (s : Stacks B) (v : Register) (he : s none=[]) :
    Ticks (TM2.step machine) (2*(s (some b)).length+2)
      ⟨some (.seed b),v,s⟩
      ⟨some .done,none,set s (serial (s (some b))) b []⟩ := by
  let xs : List Bool := s (some b)
  have hp : TM2.step machine ⟨some (.seed b),v,s⟩ =
      some ⟨some (.read b),v,set s [none] b xs⟩ := by
    simp only [TM2.step,machine,TM2.stepAux,he]
    congr 1
    congr 1
    funext k
    cases k with
    | none => simp [Function.update]; rfl
    | some k =>
      by_cases h : k=b
      · subst k; simp [Function.update,xs,RectangleSerialFieldTM2.set]
      · simp [RectangleSerialFieldTM2.set,Function.update,h]
  have h := consume b xs [none] s v
  have ht := ticks_join (ticks_one hp) h
  have htime : 1+(2*xs.length+1)=2*xs.length+2 := by omega
  rw [htime] at ht
  exact ht

theorem output_ownership (b : B) (s : Stacks B) :
    let t := set s (serial (s (some b))) b []
    t none=serial (s (some b)) ∧ t (some b)=[] ∧
      ∀ k, k≠b → t (some k)=s (some k) := by
  refine ⟨RectangleSerialFieldTM2.set_input ..,RectangleSerialFieldTM2.set_owner ..,?_⟩
  intro k hk
  simp [RectangleSerialFieldTM2.set,Function.update,hk]

open Turing.TM2to1 CountedTapeShuttle

/-- Actual one-tape compiler execution of the terminal encoding. Its cost
depends only on the existing maximum physical bank length. -/
theorem encode_one_tape (b : B) (s : Stacks B) (v : Register) (he : s none=[])
    (N : ℕ) (hN : Bounded s N) (x : TapeCfg (@Alphabet B) (Phase B) Register)
    (hx : TrCfg ⟨some (.seed b),v,s⟩ x) :
    ∃ y : TapeCfg (@Alphabet B) (Phase B) Register, ∃ t≤(2*N+2)*(2*(N+(2*N+2))+4),
      TrCfg ⟨some .done,none,set s (serial (s (some b))) b []⟩ y ∧
      Ticks (TM1.step (tr machine)) t x y := by
  obtain ⟨y,t,ht,hy,hr⟩ := CountedStackCompiler.translate_run machine
    (encode b s v he) hx N 1 hN stack_calls
  refine ⟨y,t,ht.trans ?_,hy,hr⟩
  simp only [Nat.mul_one,Nat.one_mul]
  have h : 2*(s (some b)).length+2≤2*N+2 := by have := hN (some b); omega
  exact Nat.mul_le_mul h (by omega)

instance : Inhabited (Phase B) := ⟨.done⟩

variable [Fintype B]

omit [DecidableEq B] in
private theorem stmt_support (q : Stmt B) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support : ∃ S, TM1.Supports (tr (@machine B)) S := by
  have h : TM2.Supports (@machine B) Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

end Patience.Orders.Query.RectangleSerialOutputTM2
