module
public import Patience.OrdersRectangleFallbackMachine
public import Patience.OrdersPreservedCompareTM2
public import Patience.OrdersSpanWordTransformTM2
public import Patience.OrdersStackLinker

/-! Exact standard fallback for the three source branches. A padded
column selects the original quantum owner; it does not copy its word. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleFallbackTM2
open Turing Patience.Orders.Binary
open StackLinker ConditionalTM2 CountedStackCompiler

abbrev Mode := RectangleFallbackMachine.Mode
abbrev CP := PreservedCompareTM2.Phase
abbrev WP := SpanWordTransformTM2.Phase
abbrev Register := PreservedCompareTM2.Register

inductive Bank | row | column | quantum | output | saveL | saveR | reversed
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool

inductive Phase
  | start (m : Mode) | first (p : CP) | second (firstGE : Bool) (p : CP)
  | mask (p : WP) | done (useQuantum : Bool)
instance : Finite Phase := by
  let f : Phase → Mode ⊕ (CP ⊕ ((Bool × CP) ⊕ (WP ⊕ Bool)))
    | .start m => .inl m
    | .first p => .inr (.inl p)
    | .second b p => .inr (.inr (.inl (b,p)))
    | .mask p => .inr (.inr (.inr (.inl p)))
    | .done b => .inr (.inr (.inr (.inr b)))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

instance : Inhabited Phase := ⟨.start .zero⟩
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def cmpSlot (reverse : Bool) : PreservedCompareTM2.Bank → Bank
  | .left => if reverse then .column else .row
  | .right => if reverse then .row else .column
  | .saveL => .saveL
  | .saveR => .saveR

def cmpLayout (reverse : Bool) : Layout PreservedCompareTM2.Alphabet Alphabet :=
  ⟨⟨cmpSlot reverse,by intro a b h; cases reverse <;> cases a <;> cases b <;> simp_all [cmpSlot]⟩,
    fun _ => Equiv.refl Bool⟩

def maskSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .quantum
  | .save => .saveL
  | .rev => .reversed
  | .out => .output

def maskLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨maskSlot,by decide⟩,fun _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .start .zero => .goto (fun _ => .mask (.take (.mask false)))
  | .start .value => .goto (fun _ => .done true)
  | .start .identity => .goto (fun _ => .first (.left false))
  | .first p => relocate (cmpLayout false) Phase.first
      (fun b => .second (b.getD false) (.left false)) (PreservedCompareTM2.machine p)
  | .second a p => relocate (cmpLayout true) (Phase.second a)
      (fun b => .mask (.take (.mask (a && b.getD false)))) (PreservedCompareTM2.machine p)
  | .mask p => relocate maskLayout Phase.mask (fun _ => .done false) (SpanWordTransformTM2.machine p)
  | .done _ => .halt

theorem stack_calls (p : Phase) : stackCalls (machine p) ≤ 1 := by
  cases p with
  | start m => cases m <;> exact Nat.zero_le _
  | first p | second a p => simp only [machine,relocate_calls]; exact PreservedCompareTM2.stack_calls p
  | mask p => simp only [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | done _ => exact Nat.zero_le _

def owned (i j q o : List Bool) : Stacks
  | .row => i | .column => j | .quantum => q | .output => o
  | _ => []

def outputBank (useQuantum : Bool) : Bank := if useQuantum then .quantum else .output

private theorem linked_exact {B L : Type} [DecidableEq B] {Γ : B → Type}
    (e : Layout Γ Alphabet) (tag : L → Phase) (finish : Register → Phase)
    (child : L → TM2.Stmt Γ L Register)
    (hCode : ∀ pc, machine (tag pc)=relocate e tag finish (child pc))
    {p : L} {v v' : Register} {s s' : Stacks} {n : ℕ}
    (h : Ticks (TM2.step child) n ⟨some p,v,project e s⟩ ⟨none,v',project e s'⟩)
    (hf : ∀ j, (∀ k, j≠e.slot k) → s' j=s j) :
    Ticks (TM2.step machine) n ⟨some (tag p),v,s⟩ ⟨some (finish v'),v',s'⟩ := by
  obtain ⟨t,ht,hProj,hFrame⟩ := halt_to_next e tag finish child machine hCode h
    (b := ⟨some (tag p),v,s⟩) ⟨rfl,rfl,rfl⟩
  have hS : t=s' := by
    funext j
    by_cases hm : ∃ k, j=e.slot k
    · obtain ⟨k,rfl⟩ := hm
      exact (List.map_injective_iff.mpr (e.symbols k).symm.injective) (congrFun hProj k)
    · have hn : ∀ k, j≠e.slot k := fun k hk => hm ⟨k,hk⟩
      exact (hFrame _ hn).trans (hf _ hn).symm
  simpa only [hS] using ht

def cmpTag (first : Option Bool) : CP → Phase :=
  match first with | none => Phase.first | some b => Phase.second b

def cmpNext (first : Option Bool) (v : Register) : Phase :=
  match first with
  | none => .second (v.getD false) (.left false)
  | some a => .mask (.take (.mask (a && v.getD false)))

theorem compare_round (first : Option Bool) (w i j : ℕ) (q out : List Bool) (v : Register) :
    let s := owned (bits w i) (bits w j) q out
    let x := if first.isSome then j else i
    let y := if first.isSome then i else j
    let b := (conditional w x y).1.2
    ∃ k≤8*w+4, Ticks (TM2.step machine) k
      ⟨some (cmpTag first (.left false)),v,s⟩
      ⟨some (cmpNext first (some b)),some b,s⟩ := by
  dsimp only
  obtain ⟨k,hk,h⟩ := PreservedCompareTM2.encoded_compare w
    (if first.isSome then j else i) (if first.isSome then i else j) v
  refine ⟨k,hk,?_⟩
  apply linked_exact (cmpLayout first.isSome) (cmpTag first) (cmpNext first) PreservedCompareTM2.machine
    (by intro p; cases first <;> rfl)
    (v' := some (conditional w (if first.isSome then j else i) (if first.isSome then i else j)).1.2)
  · convert h using 1 <;> (congr 1; funext k; cases first <;> cases k <;>
      simp [project,cmpLayout,cmpSlot,owned,PreservedCompareTM2.bank,PreservedCompareMachine.start])
  · intro _ _
    rfl

theorem mask_round (b : Bool) (i j q : List Bool) (v : Register) :
    ∃ k≤SpanWordTransformMachine.price q.length+1, ∃ r,
      Ticks (TM2.step machine) k
        ⟨some (.mask (.take (.mask b))),v,owned i j q []⟩
        ⟨some (.done false),r,owned i j q (SpanWordTransformMachine.word (.mask b) q)⟩ := by
  obtain ⟨k,hk,r,h⟩ := SpanWordTransformTM2.encoded_transform (.mask b) q v
  refine ⟨k,hk,r,?_⟩
  apply linked_exact maskLayout Phase.mask (fun _ => .done false) SpanWordTransformTM2.machine
    (fun _ => rfl)
  · convert h using 1 <;> (congr 1; funext k; cases k <;>
      simp [project,maskLayout,maskSlot,owned,SpanWordTransformTM2.bank,SpanWordTransformMachine.start])
  · intro j hj
    cases j <;> first | rfl | (exfalso; exact hj .out rfl)

private theorem zeros (w : ℕ) : bits w 0=List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [bits,List.replicate_succ] using congrArg (false::·) ih

theorem physical_zero (w i j q : ℕ) (v : Register) :
    ∃ k≤7*w+5, ∃ r, Ticks (TM2.step machine) k
      ⟨some (.start .zero),v,owned (bits w i) (bits w j) (bits w q) []⟩
      ⟨some (.done false),r,owned (bits w i) (bits w j) (bits w q) (bits w 0)⟩ := by
  obtain ⟨k,hk,r,h⟩ := mask_round false (bits w i) (bits w j) (bits w q) v
  rw [SpanWordTransformMachine.word_mask_false,bits_length,←zeros] at h
  exact ⟨1+k,by unfold SpanWordTransformMachine.price at hk; rw [bits_length] at hk; omega,
    r,ticks_join (ticks_one rfl) h⟩

theorem physical_value (w i j q : ℕ) (v : Register) :
    Ticks (TM2.step machine) 1
      ⟨some (.start .value),v,owned (bits w i) (bits w j) (bits w q) []⟩
      ⟨some (.done true),v,owned (bits w i) (bits w j) (bits w q) []⟩ := ticks_one rfl

theorem physical_identity {w i j : ℕ} (hi : i<2^w) (hj : j<2^w) (q : ℕ) (v : Register) :
    ∃ k≤23*w+13, ∃ r, Ticks (TM2.step machine) k
      ⟨some (.start .identity),v,owned (bits w i) (bits w j) (bits w q) []⟩
      ⟨some (.done false),r,owned (bits w i) (bits w j) (bits w q)
        (bits w (if i=j then q else 0))⟩ := by
  obtain ⟨k,hk,p1⟩ := compare_round none w i j (bits w q) [] v
  let a := (conditional w i j).1.2
  let b := (conditional w j i).1.2
  obtain ⟨l,hl,p2⟩ := compare_round (some a) w i j (bits w q) [] (some a)
  obtain ⟨t,ht,r,p3⟩ := mask_round (a&&b) (bits w i) (bits w j) (bits w q) (some b)
  have hab : (a&&b)=decide (i=j) := by
    unfold a b
    rw [conditional_spec hi hj,conditional_spec hj hi]
    by_cases h : i=j
    · subst j; simp
    · by_cases hh : i≤j
      · have h' : ¬ (j ≤ i) := fun h' => h (le_antisymm hh h')
        simp [h,hh,h']
      · simp [h,hh]
  have hout : SpanWordTransformMachine.word (.mask (a&&b)) (bits w q) =
      bits w (if i=j then q else 0) := by
    rw [hab]
    by_cases h : i=j
    · simp [h,SpanWordTransformMachine.word_mask_true]
    · simp [h,SpanWordTransformMachine.word_mask_false,bits_length,←zeros]
  rw [hout] at p3
  have pstart : Ticks (TM2.step machine) 1
      ⟨some (.start .identity),v,owned (bits w i) (bits w j) (bits w q) []⟩
      ⟨some (.first (.left false)),v,owned (bits w i) (bits w j) (bits w q) []⟩ := ticks_one rfl
  have p := ticks_join (ticks_join (ticks_join pstart p1) p2) p3
  refine ⟨1+k+l+t,?_,r,p⟩
  unfold SpanWordTransformMachine.price at ht
  rw [bits_length] at ht
  omega


def payoffWord (m : Mode) (w i j q : ℕ) : List Bool :=
  match m with
  | .zero => bits w 0
  | .value => bits w q
  | .identity => bits w (if i=j then q else 0)

def useQuantum : Mode → Bool
  | .value => true
  | _ => false

def finishWord (m : Mode) (w i j q : ℕ) : List Bool :=
  if useQuantum m then [] else payoffWord m w i j q

/-- Common actual fallback bound. The output is the designated physical
owner, and in the value branch the output scratch is still empty. -/
theorem physical_fallback {w i j : ℕ} (hi : i<2^w) (hj : j<2^w)
    (m : Mode) (q : ℕ) (v : Register) :
    ∃ k≤23*w+13, ∃ r,
      let s := owned (bits w i) (bits w j) (bits w q) (finishWord m w i j q)
      Ticks (TM2.step machine) k
        ⟨some (.start m),v,owned (bits w i) (bits w j) (bits w q) []⟩
        ⟨some (.done (useQuantum m)),r,s⟩ ∧
      s (outputBank (useQuantum m))=payoffWord m w i j q := by
  cases m with
  | zero =>
    obtain ⟨k,hk,r,h⟩ := physical_zero w i j q v
    exact ⟨k,by omega,r,h,rfl⟩
  | value =>
    exact ⟨1,by omega,v,physical_value w i j q v,rfl⟩
  | identity =>
    obtain ⟨k,hk,r,h⟩ := physical_identity hi hj q v
    exact ⟨k,hk,r,h,rfl⟩

open Turing.TM2to1 CountedTapeShuttle

def tapePolynomial (w : ℕ) : ℕ :=
  let T := 23*w+13
  T*(1+(2*(w+T)+3))

/-- Actual active one-tape fallback, from its already encoded bank frame,
with its selected output owner still represented in finite control. -/
theorem physical_fallback_one_tape {w i j : ℕ} (hi : i<2^w) (hj : j<2^w)
    (m : Mode) (q : ℕ) (v : Register)
    (x : TapeCfg Alphabet Phase Register)
    (hx : TrCfg ⟨some (.start m),v,owned (bits w i) (bits w j) (bits w q) []⟩ x) :
    ∃ y : TapeCfg Alphabet Phase Register, ∃ ticks≤tapePolynomial w, ∃ r,
      let s := owned (bits w i) (bits w j) (bits w q) (finishWord m w i j q)
      TrCfg ⟨some (.done (useQuantum m)),r,s⟩ y ∧
      Ticks (TM1.step (tr machine)) ticks x y ∧
      s (outputBank (useQuantum m))=payoffWord m w i j q := by
  obtain ⟨k,hk,r,h,hs⟩ := physical_fallback hi hj m q v
  have hb : Bounded (owned (bits w i) (bits w j) (bits w q) []) w := by
    intro b
    cases b <;> simp [owned,bits_length]
  obtain ⟨y,t,ht,hy,he⟩ := translate_run machine h hx w 1 hb stack_calls
  refine ⟨y,t,ht.trans ?_,r,hy,he,hs⟩
  simp only [tapePolynomial,one_mul,mul_one]
  exact Nat.mul_le_mul hk (by omega)

end Patience.Orders.Query.RectangleFallbackTM2
