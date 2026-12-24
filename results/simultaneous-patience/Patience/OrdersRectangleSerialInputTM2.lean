module
public import Patience.OrdersRectangleSerialFieldTM2
public import Patience.OrdersRectangleRawSimpleTM2

/-! # Six-field serial binary rectangle ABI
All six fields are padded to one common width before serialization. The input
is one finite-alphabet stream, with MSB-first fields in the literal order
rows, columns, rank, quantum, row index, column index. After decoding all
fields, the stream is empty and the exact existing raw bank layout is present.
-/
@[expose] public section
namespace Patience.Orders.Query.RectangleSerialInputTM2
open Turing Function Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls Bounded)
open RectangleSerialFieldTM2 (serial set decode)
abbrev B := RectangleRawSimpleTM2.Bank
abbrev Bank := RectangleSerialFieldTM2.Bank B
abbrev Alphabet := @RectangleSerialFieldTM2.Alphabet B
abbrev Phase := RectangleSerialFieldTM2.Phase B
abbrev Stacks := RectangleSerialFieldTM2.Stacks B
abbrev Register := RectangleSerialFieldTM2.Register
abbrev Cfg := RectangleSerialFieldTM2.Cfg B
abbrev Stmt := RectangleSerialFieldTM2.Stmt B
abbrev front (k : RectangleFrontTM2.Bank) : B := .inl k

def after : B → Option B
  | .inl .rows => some (front .columns)
  | .inl .columns => some (front .rank)
  | .inl .rank => some (front .quantum)
  | .inl .quantum => some (front .rowIndex)
  | .inl .rowIndex => some (front .columnIndex)
  | _ => none

def machine : Phase → Stmt
  | .next b => match after b with
    | some k => .goto (fun _ => .read k)
    | none => .halt
  | p => RectangleSerialFieldTM2.machine p

theorem stack_calls (p : Phase) : stackCalls (machine p) ≤ 1 := by
  cases p with
  | read b => exact Nat.le_refl _
  | write b x => exact Nat.le_refl _
  | next b =>
    simp only [machine]
    cases after b <;> simp only [stackCalls] <;> exact Nat.zero_le _

private theorem transfer {a z : Cfg} {n : ℕ}
    (h : Ticks (TM2.step RectangleSerialFieldTM2.machine) n a z)
    (hz : z.l≠none) : Ticks (TM2.step machine) n a z := by
  induction h with
  | nil => exact .nil _
  | @cons n a d z hs ht ih =>
    have hd : d.l≠none := by
      cases ht with
      | nil => exact hz
      | cons h _ =>
        intro he
        rcases d with ⟨l,v,s⟩
        change l=none at he
        subst l
        cases h
    have eq : TM2.step machine a = some d := by
      rcases a with ⟨l,v,s⟩
      cases l with
      | none => cases hs
      | some p =>
        cases p with
        | read | write => exact hs
        | next b =>
          have e : d=⟨none,v,s⟩ := Option.some.inj hs.symm
          exact False.elim (hd (congrArg TM2.Cfg.l e))
    exact .cons eq (ih hz)

def wire (w m n rank q i j : ℕ) : List (Option Bool) :=
  serial (bits w m) ++ serial (bits w n) ++ serial (bits w rank) ++
  serial (bits w q) ++ serial (bits w i) ++ serial (bits w j)

def startBanks (stream : List (Option Bool)) : Stacks
  | none => stream
  | some _ => []

def embed (stream : List (Option Bool)) (s : RectangleRawSimpleTM2.Stacks) : Stacks
  | none => stream
  | some k => s k

def initial (w m n rank q i j : ℕ) : Cfg :=
  ⟨some (.read (front .rows)),none,startBanks (wire w m n rank q i j)⟩

def endBanks (w m n rank q i j : ℕ) : Stacks :=
  embed [] (RectangleRawSimpleTM2.rawInput w m n rank q i j none).stk

theorem wire_length (w m n rank q i j : ℕ) :
    (wire w m n rank q i j).length=6*(w+1) := by
  simp [wire,serial,bits_length]
  omega

private theorem field_then (b k : B) (hn : after b=some k)
    (xs : List Bool) (tail : List (Option Bool)) (s : Stacks) (v : Register)
    (he : s (some b)=[]) (hi : s none=serial xs++tail) :
    Ticks (TM2.step machine) (2*xs.length+2)
      ⟨some (.read b),v,s⟩ ⟨some (.read k),none,set s tail b xs⟩ := by
  have h := transfer (decode b xs tail s v he hi) (by simp)
  have hs : TM2.step machine ⟨some (.next b),none,set s tail b xs⟩ =
      some ⟨some (.read k),none,set s tail b xs⟩ := by
    simp only [TM2.step,machine,hn,TM2.stepAux]
  simpa only [Nat.add_assoc] using ticks_join h (ticks_one hs)

private theorem field_last (b : B) (xs : List Bool) (s : Stacks) (v : Register)
    (he : s (some b)=[]) (hi : s none=serial xs) :
    Ticks (TM2.step machine) (2*xs.length+1)
      ⟨some (.read b),v,s⟩ ⟨some (.next b),none,set s [] b xs⟩ :=
  transfer (decode b xs [] s v he (by simpa using hi)) (by simp)

theorem parse (w m n rank q i j : ℕ) :
    Ticks (TM2.step machine) (12*w+11) (initial w m n rank q i j)
      ⟨some (.next (front .columnIndex)),none,endBanks w m n rank q i j⟩ := by
  let M := bits w m
  let N := bits w n
  let R := bits w rank
  let Q := bits w q
  let I := bits w i
  let J := bits w j
  let t₁ := serial N ++ serial R ++ serial Q ++ serial I ++ serial J
  let t₂ := serial R ++ serial Q ++ serial I ++ serial J
  let t₃ := serial Q ++ serial I ++ serial J
  let t₄ := serial I ++ serial J
  let t₅ := serial J
  let s₀ := startBanks (wire w m n rank q i j)
  let s₁ := set s₀ t₁ (front .rows) M
  let s₂ := set s₁ t₂ (front .columns) N
  let s₃ := set s₂ t₃ (front .rank) R
  let s₄ := set s₃ t₄ (front .quantum) Q
  let s₅ := set s₄ t₅ (front .rowIndex) I
  let s₆ := set s₅ [] (front .columnIndex) J
  have h₁ := field_then (front .rows) (front .columns) rfl M t₁ s₀ none rfl
    (by simp [s₀,startBanks,wire,t₁,M,N,R,Q,I,J,List.append_assoc]; rfl)
  have h₂ := field_then (front .columns) (front .rank) rfl N t₂ s₁ none rfl
    (by simp [s₁,t₁,t₂,List.append_assoc]; rfl)
  have h₃ := field_then (front .rank) (front .quantum) rfl R t₃ s₂ none rfl
    (by simp [s₂,t₂,t₃,List.append_assoc]; rfl)
  have h₄ := field_then (front .quantum) (front .rowIndex) rfl Q t₄ s₃ none rfl
    (by simp [s₃,t₃,t₄,List.append_assoc]; rfl)
  have h₅ := field_then (front .rowIndex) (front .columnIndex) rfl I t₅ s₄ none rfl
    (by simp [s₄,t₄,t₅]; rfl)
  have h₆ := field_last (front .columnIndex) J s₅ none rfl (by simp [s₅,t₅]; rfl)
  have he : s₆=endBanks w m n rank q i j := by
    funext k
    cases k with
    | none => rfl
    | some k =>
      rcases k with b | (b | b)
      · cases b <;> rfl
      · cases b <;> rfl
      · cases b <;> rfl
  have h := ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅) h₆
  change Ticks (TM2.step machine) _ _ ⟨some (.next (front .columnIndex)),none,s₆⟩ at h
  rw [he] at h
  have e : ((2*M.length+2)+(2*N.length+2)+(2*R.length+2)+(2*Q.length+2)+
      (2*I.length+2)+(2*J.length+1))=12*w+11 := by
    simp [M,N,R,Q,I,J,bits_length]
    omega
  rw [e] at h
  exact h

theorem initial_bound (w m n rank q i j : ℕ) :
    Bounded (initial w m n rank q i j).stk (6*(w+1)) := by
  intro k
  cases k with
  | none => exact le_of_eq (wire_length ..)
  | some k => exact Nat.zero_le _

open Turing.TM2to1 CountedTapeShuttle

/-- Actual single-tape parser refinement, counting all decoding transitions. -/
theorem parse_one_tape (w m n rank q i j : ℕ)
    (x : TapeCfg Alphabet Phase Register) (hx : TrCfg (initial w m n rank q i j) x) :
    ∃ y : TapeCfg Alphabet Phase Register, ∃ t≤(12*w+11)*(2*(6*(w+1)+(12*w+11))+4),
      TrCfg ⟨some (.next (front .columnIndex)),none,endBanks w m n rank q i j⟩ y ∧
      Ticks (TM1.step (tr machine)) t x y := by
  obtain ⟨y,t,ht,he,hr⟩ := CountedStackCompiler.translate_run machine
    (parse w m n rank q i j) hx _ 1 (initial_bound w m n rank q i j) stack_calls
  exact ⟨y,t,by simpa [Nat.mul_one,Nat.one_mul,Nat.add_comm 1] using ht,he,hr⟩

end Patience.Orders.Query.RectangleSerialInputTM2
