module
public import Patience.OrdersCapIncrementTM2

/-! # Literal standard saturated subtraction in CapArithmetic -/
@[expose] public section
namespace Patience.Orders.Query.CapMinusTM2
open Turing Function Patience.Orders.Binary
open StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls)

inductive Bank | source | literal | litSave | litRev | saveL | saveR | reverse | packet
  | subA | subB | trial | maskSave | maskRev | out
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Register := ConditionalTM2.Register
inductive Phase
  | lit (p : SpanWordTransformTM2.Phase)
  | packet (p : SpanPacketTM2.Phase)
  | subtract (p : ConditionalTM2.Phase)
  | popFlag
  | mask (p : SpanWordTransformTM2.Phase)
  | done

instance : Finite Phase := by
  let f : Phase → SpanWordTransformTM2.Phase ⊕ (SpanPacketTM2.Phase ⊕
      (ConditionalTM2.Phase ⊕ (Unit ⊕ (SpanWordTransformTM2.Phase ⊕ Unit)))) :=
    fun
    | .lit p => .inl p
    | .packet p => .inr (.inl p)
    | .subtract p => .inr (.inr (.inl p))
    | .popFlag => .inr (.inr (.inr (.inl ())))
    | .mask p => .inr (.inr (.inr (.inr (.inl p))))
    | .done => .inr (.inr (.inr (.inr (.inr ()))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := Bank → List Bool

def litSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .source | .save => .litSave | .rev => .litRev | .out => .literal
def packSlot : SpanPacketTM2.Bank → Bank
  | .left => .source | .right => .literal | .saveL => .saveL
  | .saveR => .saveR | .reversed => .reverse | .packet => .packet
def subSlot : ConditionalTM2.Bank → Bank
  | .input => .packet | .original => .subA | .difference => .subB | .output => .trial
def maskSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .trial | .save => .maskSave | .rev => .maskRev | .out => .out
def litLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨litSlot,by intro a b h; cases a <;> cases b <;> simp_all [litSlot]⟩,fun _ => Equiv.refl Bool⟩
def packLayout : Layout SpanPacketTM2.Alphabet Alphabet :=
  ⟨⟨packSlot,by intro a b h; cases a <;> cases b <;> simp_all [packSlot]⟩,fun _ => Equiv.refl Bool⟩
def subLayout : Layout ConditionalTM2.Alphabet Alphabet :=
  ⟨⟨subSlot,by intro a b h; cases a <;> cases b <;> simp_all [subSlot]⟩,fun _ => Equiv.refl Bool⟩
def maskLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨maskSlot,by intro a b h; cases a <;> cases b <;> simp_all [maskSlot]⟩,fun _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .lit p => relocate litLayout Phase.lit (fun _ => .packet ⟨.left,false⟩) (SpanWordTransformTM2.machine p)
  | .packet p => relocate packLayout Phase.packet (fun _ => .subtract (.left false)) (SpanPacketTM2.machine p)
  | .subtract p => relocate subLayout Phase.subtract (fun _ => .popFlag) (ConditionalTM2.machine p)
  | .popFlag => .pop .trial (fun _ x => x) (.goto (fun x => .mask (.take (.mask (x.getD false)))))
  | .mask p => relocate maskLayout Phase.mask (fun _ => .done) (SpanWordTransformTM2.machine p)
  | .done => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | lit p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | packet p => rw [machine,relocate_calls]; exact SpanPacketTM2.stack_calls p
  | subtract p => rw [machine,relocate_calls]; exact ConditionalTM1.stack_calls p
  | mask p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | _ => decide

structure Values where
  source : List Bool := []
  literal : List Bool := []
  packet : List Bool := []
  trial : List Bool := []
  out : List Bool := []

def owned (s : Values) : Stacks
  | .source => s.source | .literal => s.literal | .packet => s.packet
  | .trial => s.trial | .out => s.out
  | _ => []

def input (d : Fin 32) (xs : List Bool) (v : Register) : Cfg :=
  ⟨some (.lit (.take (.literal d))),v,owned ⟨xs,[],[],[],[]⟩⟩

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


theorem literal_round (d : Fin 32) (s : Values) (v : Register) (he : s.literal=[]) :
    ∃ n≤7*s.source.length+4, ∃ r,
      Ticks (TM2.step machine) n ⟨some (.lit (.take (.literal d))),v,owned s⟩
        ⟨some (.packet ⟨.left,false⟩),r,owned {s with literal := bits s.source.length d.val}⟩ := by
  obtain ⟨k,hk,r,h⟩ := SpanWordTransformTM2.encoded_literal d s.source v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact litLayout Phase.lit (fun _ => .packet ⟨.left,false⟩)
    SpanWordTransformTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,litLayout,litSlot,owned,SpanWordTransformTM2.bank,SpanWordTransformMachine.start,he])
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .out rfl)

theorem packet_round (s : Values) (v : Register) (he : s.packet=[])
    (hl : s.source.length=s.literal.length) :
    ∃ n≤14*s.source.length+6, ∃ r,
      Ticks (TM2.step machine) n ⟨some (.packet ⟨.left,false⟩),v,owned s⟩
        ⟨some (.subtract (.left false)),r,owned {s with packet := ConditionalMachine.interleave s.source s.literal}⟩ := by
  obtain ⟨k,hk,r,h⟩ := SpanPacketTM2.encoded_packet false s.source s.literal hl v
  refine ⟨k,by simpa [SpanPacketMachine.price] using hk,r,?_⟩
  apply linked_exact packLayout Phase.packet (fun _ => .subtract (.left false))
    SpanPacketTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,packLayout,packSlot,owned,SpanPacketTM2.bank,SpanPacketMachine.start,he])
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .packet rfl)

theorem subtract_round (s : Values) (v : Register) (w x y : ℕ)
    (hx : x<2^w) (hy : y<2^w)
    (hp : s.packet=ConditionalMachine.interleave (bits w x) (bits w y)) (ht : s.trial=[]) :
    ∃ k≤7*w+4, ∃ r, Ticks (TM2.step machine) k
      ⟨some (.subtract (.left false)),v,owned s⟩
      ⟨some .popFlag,r,owned {s with packet := [],trial := decide (y≤x)::bits w (if x<y then x else x-y)}⟩ := by
  let c := ConditionalMachine.start (ConditionalMachine.interleave (bits w x) (bits w y))
  have hRun := (ConditionalMachine.io_correct w x y hx hy).2
  have hTerm : ConditionalTM2.terminal (ConditionalMachine.run (7*w+3) c).pc=true := by
    rw [show ConditionalMachine.run (7*w+3) c=_ from hRun]; rfl
  obtain ⟨k,hk,r,h⟩ := ConditionalTM2.actual_execution (7*w+3) c v hTerm
  rw [show ConditionalMachine.run (7*w+3) c=_ from hRun] at h
  refine ⟨k,by omega,r,?_⟩
  apply linked_exact subLayout Phase.subtract (fun _ => .popFlag) ConditionalTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,subLayout,subSlot,owned,ConditionalTM2.bank,ConditionalMachine.start,c,hp,ht])
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .input rfl) | (exfalso; exact hj .output rfl)

theorem pop_round (v : Register) (s : Values) (b : Bool) (trial : List Bool)
    (ht : s.trial=b::trial) :
    Ticks (TM2.step machine) 1 ⟨some .popFlag,v,owned s⟩
      ⟨some (.mask (.take (.mask b))),some b,owned {s with trial := trial}⟩ := by
  apply ticks_one
  have hh : owned s Bank.trial=b::trial := ht
  simp only [TM2.step, machine, TM2.stepAux,hh,List.head?_cons,List.tail_cons,Option.getD_some]
  congr 2
  funext k
  cases k <;> simp [owned]

theorem mask_round (s : Values) (v : Register) (b : Bool) (he : s.out=[]) :
    ∃ k≤7*s.trial.length+4, ∃ r, Ticks (TM2.step machine) k
      ⟨some (.mask (.take (.mask b))),v,owned s⟩
      ⟨some .done,r,owned {s with out := SpanWordTransformMachine.word (.mask b) s.trial}⟩ := by
  obtain ⟨k,hk,r,h⟩ := SpanWordTransformTM2.encoded_transform (.mask b) s.trial v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact maskLayout Phase.mask (fun _ => .done) SpanWordTransformTM2.machine (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext b; cases b <;>
      simp [project,maskLayout,maskSlot,owned,SpanWordTransformTM2.bank,SpanWordTransformMachine.start,he])
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .out rfl)

theorem encoded_minus (d : Fin 32) {w x : ℕ} (hx : x<2^w) (hd : d.val<2^w) (v : Register) :
    let trial := if x<d.val then x else x-d.val
    ∃ n≤35*w+20, ∃ r,
      Ticks (TM2.step machine) n (input d (bits w x) v)
        ⟨none,r,owned ⟨bits w x,bits w d.val,[],bits w trial,bits w (x-d.val)⟩⟩ := by
  dsimp only
  let xs := bits w x
  let ds := bits w d.val
  let t := bits w (if x<d.val then x else x-d.val)
  let b := decide (d.val≤x)
  let s₀ : Values := ⟨xs,[],[],[],[]⟩
  let s₁ : Values := ⟨xs,ds,[],[],[]⟩
  let s₂ : Values := ⟨xs,ds,ConditionalMachine.interleave xs ds,[],[]⟩
  let s₃ : Values := ⟨xs,ds,[],b::t,[]⟩
  let s₄ : Values := ⟨xs,ds,[],t,[]⟩
  let s₅ : Values := ⟨xs,ds,[],t,bits w (x-d.val)⟩
  obtain ⟨j,hj,r₁,h₁⟩ := literal_round d s₀ v rfl
  have h₁' : Ticks (TM2.step machine) j (input d xs v) ⟨some (.packet ⟨.left,false⟩),r₁,owned s₁⟩ := by
    simpa only [s₀,s₁,xs,ds,bits_length,input] using h₁
  obtain ⟨k,hk,r₂,h₂⟩ := packet_round s₁ r₁ rfl (by simp [s₁,xs,ds,bits_length])
  have h₂' : Ticks (TM2.step machine) k ⟨some (.packet ⟨.left,false⟩),r₁,owned s₁⟩
      ⟨some (.subtract (.left false)),r₂,owned s₂⟩ := h₂
  obtain ⟨l,hl,r₃,h₃⟩ := subtract_round s₂ r₂ w x d.val hx hd rfl rfl
  have h₃' : Ticks (TM2.step machine) l ⟨some (.subtract (.left false)),r₂,owned s₂⟩
      ⟨some .popFlag,r₃,owned s₃⟩ := h₃
  have h₄ : Ticks (TM2.step machine) 1 ⟨some .popFlag,r₃,owned s₃⟩
      ⟨some (.mask (.take (.mask b))),some b,owned s₄⟩ := pop_round r₃ s₃ b t rfl
  obtain ⟨m,hm,r₄,h₅⟩ := mask_round s₄ (some b) b rfl
  have hmask : SpanWordTransformMachine.word (.mask b) t=bits w (x-d.val) := by
    by_cases h : d.val≤x
    · simp [b,t,h,show ¬ x<d.val by omega,SpanWordTransformMachine.word_mask_true]
    · simp [b,t,h,SpanWordTransformMachine.word_mask_false,bits_length,←DivisionMachine.bits_zero,Nat.sub_eq_zero_of_le (by omega : x≤d.val)]
  have h₅' : Ticks (TM2.step machine) m ⟨some (.mask (.take (.mask b))),some b,owned s₄⟩
      ⟨some .done,r₄,owned s₅⟩ := by simpa only [s₄,s₅,hmask] using h₅
  have h₆ : Ticks (TM2.step machine) 1 ⟨some .done,r₄,owned s₅⟩ ⟨none,r₄,owned s₅⟩ := ticks_one rfl
  simp only [s₀,s₁,s₄,xs,t,bits_length] at hj hk hm
  exact ⟨j+k+l+1+m+1,by omega,r₄,
    ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁' h₂') h₃') h₄) h₅') h₆⟩

theorem source_endpoint (three : Bool) {w x : ℕ} (hx : x<2^w)
    (hd : (CapArithmeticMachine.literal (CapArithmeticMachine.minusMode three)).val<2^w) (v : Register) :
    let mode := CapArithmeticMachine.minusMode three
    let d := CapArithmeticMachine.literal mode
    let trial := if x<d.val then x else x-d.val
    let out := CapArithmeticMachine.Result.mk (bits w x) (bits w d.val) (bits w trial) [] (bits w (x-d.val))
    CapArithmeticMachine.Within (35*w+18) (CapArithmeticMachine.start mode (bits w x)) (.done out) ∧
    ∃ n≤35*w+20, ∃ r,
      Ticks (TM2.step machine) n (input d (bits w x) v)
        ⟨none,r,owned ⟨out.source,out.literal,[],out.extra,out.out⟩⟩ :=
  ⟨CapArithmeticMachine.physical_minus three hx hd, encoded_minus _ hx hd v⟩

end Patience.Orders.Query.CapMinusTM2
