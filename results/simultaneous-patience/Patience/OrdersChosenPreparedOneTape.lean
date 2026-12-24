module
public import Patience.OrdersChosenPreparedStreamTM2

/-! # Canonical input, selected integer and actual prepared stream on one tape

This is a finite-support Mathlib TM1 run from the canonical binary
input. Its reached tape represents the exact normalized selected
order and the exact fully prepared factor stream in distinct physical
tracks. The actual transition count and stream size have uniform
polynomial bounds for each fixed program parameter A. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenPreparedOneTape
open Turing Turing.TM2to1
open Patience.Orders.Binary CountedTapeShuttle CountedStackCompiler
open ConditionalTM2 (Ticks)
open ChosenPreparedStreamTM2

instance factorFinite : Finite ChosenOrderFactorsTM2.Phase := by
  let f : ChosenOrderFactorsTM2.Phase → ChosenOrderTraceTM2.Phase ⊕ RecipeRecordStreamTM2.Phase ⊕ Unit
    | .order q => .inl q
    | .emit q => .inr (.inl q)
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f])

instance phaseFinite : Finite Phase := by
  let f : Phase → ChosenOrderFactorsTM2.Phase ⊕ SpanWordTransformTM2.Phase ⊕ TensorRecordTM2.Phase ⊕ Unit
    | .factors q => .inl q
    | .literal q => .inr (.inl q)
    | .generate q => .inr (.inr (.inl q))
    | .done => .inr (.inr (.inr ()))
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f])

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase
noncomputable instance symbols (k : Bank) : Fintype (Alphabet k) := by
  rcases k with ((k|k)|(k|k))
  · exact ChosenOrderTraceOneTape.symbols k
  · exact RecipeRecordStreamTM2.bankSymbols k
  · exact inferInstanceAs (Fintype Bool)
  · exact TensorRecordTM2.bankSymbols k

noncomputable instance banks : Fintype Bank := inferInstanceAs
  (Fintype ((ChosenOrderTraceTM2.Bank ⊕ RecipeRecordStreamTM2.Bank) ⊕
    (SpanWordTransformTM2.Bank ⊕ TensorRecordTM2.Bank)))

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support (A : ℕ) : ∃ S, TM1.Supports (tr (machine A)) S := by
  have h : TM2.Supports (machine A) Finset.univ := ⟨Finset.mem_univ _,fun q _ => stmt_support (machine A q)⟩
  exact ⟨_,tr_supports (machine A) h⟩

def tapeInput (bs : List Bool) : TapeCfg Alphabet Phase Register := TM1.init (trInit inputKey bs)

theorem input_related (bs : List Bool) : TrCfg (input bs) (tapeInput bs) :=
  trCfg_init (Γ := Alphabet) (Λ := Phase) (σ := Register) inputKey bs

theorem input_bound (bs : List Bool) : Bounded (input bs).stk bs.length := by
  intro k
  change (Function.update (β := fun j => List (Alphabet j)) (fun _ => []) inputKey bs k).length≤bs.length
  by_cases h : k=inputKey
  · subst k;rw [Function.update_self]
  · rw [Function.update_of_ne h];exact Nat.zero_le _

def tapePolynomial (A u : ℕ) :=
  let T := timeBound A u
  let B := max (A+1) 14
  T*(1+B*(2*(u+T*B)+3))

theorem selected_prepared_one_tape (A R : ℕ) (hR : 0<R) :
    let u := inputLength R
    let w := W (lastLevel A R+1) R
    let r := width (recipe A R)
    ∃ y : TapeCfg Alphabet Phase Register, ∃ k≤tapePolynomial A u, ∃ v s,
      TrCfg ⟨none,v,s⟩ y ∧ Ticks (TM1.step (tr (machine A))) k (tapeInput (bits u R)) y ∧
      result s=bits (inputLength r) r ∧
      prepared s=TensorStreamMachine.prepared w (recipe A R) ∧ (prepared s).length≤sizeBound A u ∧ accumulator s=bits (w+1) r ∧
      template s=List.replicate w false ∧ wideTemplate s=List.replicate (w+1) false := by
  intro u w r
  obtain ⟨n,hn,v,s,H,hR',hPrep,hSize,hAcc,hT,hTw⟩ := encoded_prepared (A := A) hR (inputLength_bits hR).2
  have hb : Bounded (input (bits u R)).stk u := by simpa only [bits_length] using input_bound (bits u R)
  let B := max (A+1) 14
  obtain ⟨y,k,hk,hY,hRun⟩ := CountedStackCompiler.translate_run (machine A) H
    (input_related (bits u R)) u B hb (stack_calls A)
  change n≤timeBound A u at hn
  have hnB := Nat.mul_le_mul_right B hn
  have hhead : 2*(u+n*B)+3≤2*(u+timeBound A u*B)+3 := by omega
  have htime : n*(1+B*(2*(u+n*B)+3))≤tapePolynomial A u :=
    Nat.mul_le_mul hn (Nat.add_le_add_left (Nat.mul_le_mul_left B hhead) 1)
  exact ⟨y,k,hk.trans htime,v,s,hY,hRun,hR',hPrep,hSize,hAcc,hT,hTw⟩

end Patience.Orders.Query.ChosenPreparedOneTape
