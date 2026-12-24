module
public import Patience.OrdersCapWidthTM2
public import Patience.OrdersCapIncrementTM2
public import Patience.OrdersSqrtSquareWireTM2
public import Patience.OrdersDivisionTM2

/-! # Literal standard halving in CapArithmetic
The actual literal 2 is widened by one bit; the existing restoring
divider computes the quotient and remainder from the actual reversed word.
All original banks are explicitly retained or consumed. -/
@[expose] public section
namespace Patience.Orders.Query.CapHalfTM2
open Turing Function Patience.Orders.Binary
open StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls)

inductive Bank | source | literal | litSave | litRev | widthScratch | denom | count
  | wireSave | dividend | quotient | extra | divSave | packet | inner (b : ConditionalTM2.Bank)
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .count => Unit
  | _ => Bool

instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .count => inferInstanceAs (Fintype Unit)
  | .source | .literal | .litSave | .litRev | .widthScratch | .denom | .wireSave
  | .dividend | .quotient | .extra | .divSave | .packet | .inner _ => inferInstanceAs (Fintype Bool)

abbrev Register := ConditionalTM2.Register
inductive Phase
  | lit (p : SpanWordTransformTM2.Phase)
  | width (p : CapWidthTM2.Phase)
  | wire (p : SqrtSquareWireTM2.Phase)
  | divide (p : DivisionTM2.Phase)
  | done

instance : Finite Phase := by
  let f : Phase → SpanWordTransformTM2.Phase ⊕ (CapWidthTM2.Phase ⊕
      (SqrtSquareWireTM2.Phase ⊕ (DivisionTM2.Phase ⊕ Unit))) :=
    fun
    | .lit p => .inl p
    | .width p => .inr (.inl p)
    | .wire p => .inr (.inr (.inl p))
    | .divide p => .inr (.inr (.inr (.inl p)))
    | .done => .inr (.inr (.inr (.inr ())))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

def litSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .source | .save => .litSave | .rev => .litRev | .out => .literal
def widthSlot : CapWidthTM2.Bank → Bank
  | .source => .literal | .scratch => .widthScratch | .output => .denom | .count => .count
def wireSlot : SqrtSquareWireTM2.Bank → Bank
  | .source => .source | .saved => .wireSave | .reverse => .dividend
def divSlot : DivisionTM2.Bank → Bank
  | .dividend => .dividend | .divisor => .denom | .quotient => .quotient
  | .remainder => .extra | .saved => .divSave | .packet => .packet | .inner k => .inner k
def litLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨litSlot,by intro a b h; cases a <;> cases b <;> simp_all [litSlot]⟩,fun k => by cases k <;> exact Equiv.refl Bool⟩
def widthLayout : Layout CapWidthTM2.Alphabet Alphabet :=
  ⟨⟨widthSlot,by intro a b h; cases a <;> cases b <;> simp_all [widthSlot]⟩,fun k => by cases k <;> first | exact Equiv.refl Bool | exact Equiv.refl Unit⟩
def wireLayout : Layout SqrtSquareWireTM2.Alphabet Alphabet :=
  ⟨⟨wireSlot,by intro a b h; cases a <;> cases b <;> simp_all [wireSlot]⟩,fun k => by cases k <;> exact Equiv.refl Bool⟩
def divLayout : Layout DivisionTM2.Alphabet Alphabet :=
  ⟨⟨divSlot,by intro a b h; cases a <;> cases b <;> simp_all [divSlot]⟩,fun k => by cases k <;> exact Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .lit p => relocate litLayout Phase.lit (fun _ => .width (.scan,1)) (SpanWordTransformTM2.machine p)
  | .width p => relocate widthLayout Phase.width (fun _ => .wire .read) (CapWidthTM2.machine p)
  | .wire p => relocate wireLayout Phase.wire (fun _ => .divide (.initRead,.done)) (SqrtSquareWireTM2.machine p)
  | .divide p => relocate divLayout Phase.divide (fun _ => .done) (DivisionTM2.machine p)
  | .done => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | lit p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | width p => rw [machine,relocate_calls]; exact CapWidthTM2.stack_calls p
  | wire p => rw [machine,relocate_calls]; exact SqrtSquareWireTM2.stack_calls p
  | divide p => rw [machine,relocate_calls]; exact DivisionTM2.stack_calls p
  | done => decide

structure Values where
  source : List Bool := []
  literal : List Bool := []
  denom : List Bool := []
  count : List Unit := []
  dividend : List Bool := []
  quotient : List Bool := []
  extra : List Bool := []

def owned (s : Values) : Stacks
  | .source => s.source | .literal => s.literal | .denom => s.denom
  | .count => s.count | .dividend => s.dividend | .quotient => s.quotient
  | .extra => s.extra
  | _ => []

def input (xs : List Bool) (v : Register) : Cfg :=
  ⟨some (.lit (.take (.literal 2))),v,owned ⟨xs,[],[],[],[],[],[]⟩⟩

private theorem linked_exact {B L : Type} [DecidableEq B] {Γ : B → Type}
    (e : Layout Γ Alphabet) (tag : L → Phase) (finish : Register → Phase)
    (child : L → TM2.Stmt Γ L Register)
    (hCode : ∀ pc, machine (tag pc)=relocate e tag finish (child pc))
    {p : L} {v v' : Register} {s s' : Values} {n : ℕ}
    (h : Ticks (TM2.step child) n
      ⟨some p,v,project e (owned s)⟩ ⟨none,v',project e (owned s')⟩)
    (hf : ∀ j, (∀ k, j≠e.slot k) → owned s' j=owned s j) :
    Ticks (TM2.step machine) n ⟨some (tag p),v,owned s⟩
      ⟨some (finish v'),v',owned s'⟩ := by
  obtain ⟨t,ht,hProj,hFrame⟩ := halt_to_next e tag finish child machine hCode h
    (b := ⟨some (tag p),v,owned s⟩) ⟨rfl,rfl,rfl⟩
  have hS : t=owned s' := by
    funext j
    by_cases hmem : ∃ k, j=e.slot k
    · obtain ⟨k,rfl⟩ := hmem
      have hh := congrFun hProj k
      exact (List.map_injective_iff.mpr (e.symbols k).symm.injective) hh
    · have hne : ∀ k, j≠e.slot k := fun k hk => hmem ⟨k,hk⟩
      exact (hFrame _ hne).trans (hf _ hne).symm
  simpa only [hS] using ht



theorem literal_round (s : Values) (v : Register) (he : s.literal=[]) :
    ∃ n≤7*s.source.length+4, ∃ r,
      Ticks (TM2.step machine) n ⟨some (.lit (.take (.literal 2))),v,owned s⟩
        ⟨some (.width (.scan,1)),r,owned {s with literal := bits s.source.length 2}⟩ := by
  obtain ⟨k,hk,r,h⟩ := SpanWordTransformTM2.encoded_literal 2 s.source v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact litLayout Phase.lit (fun _ => .width (.scan,1))
    SpanWordTransformTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,litLayout,litSlot,owned,SpanWordTransformTM2.bank,SpanWordTransformMachine.start,he] <;> (change List.map id _ = _; rw [List.map_id_fun]; rfl))
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .out rfl)

theorem width_round (s : Values) (v : Register) (hd : s.denom=[]) (hc : s.count=[]) :
    ∃ n≤5*s.literal.length+6, ∃ r,
      Ticks (TM2.step machine) n ⟨some (.width (.scan,1)),v,owned s⟩
        ⟨some (.wire .read),r,owned {s with literal := [],denom := s.literal++[false],count := List.replicate (s.literal.length+1) ()}⟩ := by
  obtain ⟨k,hk,r,h⟩ := CapWidthTM2.encoded_width 1 s.literal v
  refine ⟨k,by simpa using hk,r,?_⟩
  apply linked_exact widthLayout Phase.width (fun _ => .wire .read) CapWidthTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,widthLayout,widthSlot,owned,CapWidthTM2.bank,CapWidthMachine.start,hd,hc])
    all_goals first | (change List.map id _ = _; rw [List.map_id_fun]; rfl) | (constructor <;> first | rfl | (change List.map id _ = _; rw [List.map_id_fun]; rfl))
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .source rfl) | (exfalso; exact hj .output rfl) |
      (exfalso; exact hj .count rfl)

theorem wire_round (s : Values) (v : Register) (hd : s.dividend=[]) :
    ∃ n≤5*s.source.length+3, ∃ r,
      Ticks (TM2.step machine) n ⟨some (.wire .read),v,owned s⟩
        ⟨some (.divide (.initRead,.done)),r,owned {s with dividend := s.source.reverse}⟩ := by
  obtain ⟨k,hk,r,h⟩ := SqrtSquareWireTM2.encoded_wire s.source v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact wireLayout Phase.wire (fun _ => .divide (.initRead,.done)) SqrtSquareWireTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,wireLayout,wireSlot,owned,SqrtSquareWireTM2.bank,SqrtSquareWireMachine.start,hd] <;> (change List.map id _ = _; rw [List.map_id_fun]; rfl))
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .reverse rfl)

theorem divide_round (s : Values) (v : Register) (w x : ℕ) (hx : x<2^w) (hd : 2<2^w)
    (hdiv : s.dividend=(bits w x).reverse) (hden : s.denom=bits (w+1) 2)
    (hq : s.quotient=[]) (he : s.extra=[]) :
    ∃ n≤22*w^2+42*w+9, ∃ r,
      Ticks (TM2.step machine) n ⟨some (.divide (.initRead,.done)),v,owned s⟩
        ⟨some .done,r,owned {s with dividend := [],quotient := bits w (x/2),extra := bits (w+1) (x%2)}⟩ := by
  obtain ⟨k,hk,r,h⟩ := DivisionTM2.encoded_division w x 2 hx hd (by decide) v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact divLayout Phase.divide (fun _ => .done) DivisionTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,divLayout,divSlot,owned,DivisionTM2.bank,DivisionMachine.start,
        ConditionalTM2.bank,DivisionMachine.cleanInner,hdiv,hden,hq,he] <;>
        first | (change List.map id _ = _; rw [List.map_id_fun]; rfl) | (rename_i j; cases j <;> rfl))
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .dividend rfl) |
      (exfalso; exact hj .quotient rfl) | (exfalso; exact hj .remainder rfl)

theorem encoded_half {w x : ℕ} (h2 : 2<2^w) (hx : x<2^w) (v : Register) :
    ∃ n≤22*w^2+59*w+23, ∃ r,
      Ticks (TM2.step machine) n (input (bits w x) v)
        ⟨none,r,owned ⟨bits w x,[],bits (w+1) 2,List.replicate (w+1) (),[],
          bits w (x/2),bits (w+1) (x%2)⟩⟩ := by
  let xs := bits w x
  let lit := bits w 2
  let den := bits (w+1) 2
  let ct := List.replicate (w+1) ()
  let s₀ : Values := ⟨xs,[],[],[],[],[],[]⟩
  let s₁ : Values := ⟨xs,lit,[],[],[],[],[]⟩
  let s₂ : Values := ⟨xs,[],den,ct,[],[],[]⟩
  let s₃ : Values := ⟨xs,[],den,ct,xs.reverse,[],[]⟩
  let s₄ : Values := ⟨xs,[],den,ct,[],bits w (x/2),bits (w+1) (x%2)⟩
  obtain ⟨j,hj,r₁,h₁⟩ := literal_round s₀ v rfl
  have h₁' : Ticks (TM2.step machine) j (input xs v) ⟨some (.width (.scan,1)),r₁,owned s₁⟩ := by
    simpa only [s₀,s₁,xs,lit,bits_length,input] using h₁
  obtain ⟨k,hk,r₂,h₂⟩ := width_round s₁ r₁ rfl rfl
  have hden : lit++[false]=den := by
    have h := SpanPacketMachine.high_zeros (k := 1) h2
    simpa [lit,den] using h
  have h₂' : Ticks (TM2.step machine) k ⟨some (.width (.scan,1)),r₁,owned s₁⟩
      ⟨some (.wire .read),r₂,owned s₂⟩ := by
    simpa only [s₁,s₂,hden,lit,bits_length,ct] using h₂
  obtain ⟨l,hl,r₃,h₃⟩ := wire_round s₂ r₂ rfl
  have h₃' : Ticks (TM2.step machine) l ⟨some (.wire .read),r₂,owned s₂⟩
      ⟨some (.divide (.initRead,.done)),r₃,owned s₃⟩ := h₃
  obtain ⟨m,hm,r₄,h₄⟩ := divide_round s₃ r₃ w x hx h2 rfl rfl rfl rfl
  have h₄' : Ticks (TM2.step machine) m ⟨some (.divide (.initRead,.done)),r₃,owned s₃⟩
      ⟨some .done,r₄,owned s₄⟩ := h₄
  have h₅ : Ticks (TM2.step machine) 1 ⟨some .done,r₄,owned s₄⟩ ⟨none,r₄,owned s₄⟩ := ticks_one rfl
  simp only [s₀,s₁,s₂,xs,lit,bits_length] at hj hk hl
  exact ⟨j+k+l+m+1,by omega,r₄,ticks_join (ticks_join (ticks_join (ticks_join h₁' h₂') h₃') h₄') h₅⟩

theorem source_endpoint {w x : ℕ} (h2 : 2<2^w) (hx : x<2^w) (v : Register) :
    let out := CapArithmeticMachine.Result.mk (bits w x) (bits (w+1) 2)
      (bits (w+1) (x%2)) (List.replicate (w+1) ()) (bits w (x/2))
    CapArithmeticMachine.Within (22*w^2+59*w+22) (CapArithmeticMachine.start .half2 (bits w x)) (.done out) ∧
    ∃ n≤22*w^2+59*w+23, ∃ r,
      Ticks (TM2.step machine) n (input (bits w x) v)
        ⟨none,r,owned ⟨out.source,[],out.literal,out.count,[],out.out,out.extra⟩⟩ :=
  ⟨CapArithmeticMachine.physical_half h2 hx,encoded_half h2 hx v⟩

end Patience.Orders.Query.CapHalfTM2
