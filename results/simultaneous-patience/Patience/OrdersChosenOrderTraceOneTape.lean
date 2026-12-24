module
public import Patience.OrdersChosenOrderTraceTM2
public import Patience.OrdersRecipeGreedyTraceFinite
public import Patience.OrdersChosenOrderStockInitFinite

/-! # Packed cap to exact chosen order on one standard Mathlib tape

The actual source stack execution (through canonical trim) is
translated by its checked counted compiler. Both the numeric output
and the retained factor record are read from certified final tracks.
The bounded translation is a real TM1 trace, not an abstract gate cost. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenOrderTraceOneTape
open Turing Turing.TM2to1
open Patience.Orders.Binary CountedTapeShuttle CountedStackCompiler
open ConditionalTM2 (Ticks)
open ChosenOrderTraceTM2


instance finitePhase : Finite Phase := by
  let f : Phase → ChosenOrderStockInitTM2.Phase ⊕ (Bool × RecipeGreedyTraceTM2.Phase) ⊕
      (Bool × Bool × RecipeLengthTM2.Phase) ⊕ Unit
    | .stock q => .inl q
    | .trace d q => .inr (.inl (d,q))
    | .length d a q => .inr (.inr (.inl (d,a,q)))
    | .done => .inr (.inr (.inr ()))
  exact Finite.of_injective f (by intro a b h;cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase
instance symbols (k : Bank) : Fintype (Alphabet k) := by
  rcases k with (k|(k|k))
  · exact inferInstanceAs (Fintype (ChosenOrderStockInitTM2.Alphabet k))
  · exact RecipeGreedyTraceFinite.traceSymbols k
  · exact RecipeLengthTM2.bankSymbols k

noncomputable instance banks : Fintype Bank := inferInstanceAs
  (Fintype (ChosenOrderStockInitTM2.Bank ⊕ (RecipeTraceFrameTM2.Bank ⊕ RecipeLengthTM2.Bank)))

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

def tapePolynomial (A w : ℕ) :=
  let T := timeBound A w
  let B := max (A+1) 2
  T*(1+B*(2*(w+T*B)+3))

theorem selected_trace_one_tape (A R : ℕ) (hR : 0<R) :
    let u := inputLength R
    let L := lastLevel A R+1
    let w := W L R
    let D := depth A R
    let E := Nat.log 2 (R/stock D)
    let r := width (recipe A R)
    ∃ y : TapeCfg Alphabet Phase Register, ∃ k≤tapePolynomial A u, ∃ v s,
      TrCfg ⟨none,v,s⟩ y ∧ Ticks (TM1.step (tr (machine A))) k (tapeInput (bits u R)) y ∧
      result s=bits (inputLength r) r ∧
      digitRecord s=(RecipeGreedyTraceMachine.trace R D 0 (2^E)).reverse ∧
      exponents s=List.replicate E () ∧ template s=List.replicate w false := by
  intro u L w D E r
  obtain ⟨n,hn,v,s,H,hR',hD,hE,hT⟩ := encoded_canonical A R hR
  have hb : Bounded (input (bits u R)).stk u := by simpa only [bits_length] using input_bound (bits u R)
  let B := max (A+1) 2
  obtain ⟨y,k,hk,hY,hRun⟩ := CountedStackCompiler.translate_run (machine A) H
    (input_related (bits u R)) u B hb (stack_calls A)
  change n≤timeBound A u at hn
  have hnB := Nat.mul_le_mul_right B hn
  have hhead : 2*(u+n*B)+3≤2*(u+timeBound A u*B)+3 := by omega
  have htime : n*(1+B*(2*(u+n*B)+3))≤tapePolynomial A u :=
    Nat.mul_le_mul hn (Nat.add_le_add_left (Nat.mul_le_mul_left B hhead) 1)
  exact ⟨y,k,hk.trans htime,v,s,hY,hRun,hR',hD,hE,hT⟩

end Patience.Orders.Query.ChosenOrderTraceOneTape
