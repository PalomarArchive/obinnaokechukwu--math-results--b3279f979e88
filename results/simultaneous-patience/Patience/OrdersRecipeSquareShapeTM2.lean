module
public import Patience.OrdersRecipeBinaryPairArithmeticTM2
public import Patience.OrdersRecipeSquareShapeMachine
public import Patience.OrdersSqrtSquareWireTM2
public import Patience.OrdersMultiplicationTM2

/-! # Actual square shape standard stack machine
Compute the source square, sum, literal three, core, padding, literal one
and key in sequence. Each stage has static bank ownership, and the source
terminal words remain in the same physical banks. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeSquareShapeTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | size | order | multiplier | square | subtotal | three | core | padTrial | padding |
  one | keyTrial | key | scratch (i : Fin 5)
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipeLengthTM2.Register
abbrev Stacks := Bank → List Bool

inductive PairStage | sum | core | pad | key
deriving DecidableEq, Repr, Fintype
inductive LitStage | three | one
deriving DecidableEq, Repr, Fintype

inductive Phase
  | wire (p : SqrtSquareWireTM2.Phase)
  | mul (p : MultiplicationTM2.Phase)
  | pair (m : PairStage) (p : RecipeBinaryPairArithmeticTM2.Phase)
  | literal (m : LitStage) (p : SpanWordTransformTM2.Phase)
  | done
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def wireSlot : SqrtSquareWireTM2.Bank → Bank
  | .source => .order | .saved => .scratch 0 | .reverse => .multiplier
def mulSlot : MultiplicationTM2.Bank → Bank
  | .multiplier => .multiplier | .factor => .order | .accumulator => .square
  | .saved => .scratch 0 | .packet => .scratch 1
  | .inner .input => .scratch 2 | .inner .acc => .scratch 3 | .inner .output => .scratch 4
def pairSlot : PairStage → RecipeBinaryPairArithmeticTM2.Bank → Bank
  | _,.saveL => .scratch 0 | _,.saveR => .scratch 1 | _,.rev => .scratch 2 | _,.packet => .scratch 3
  | .sum,.left => .square | .sum,.right => .order | .sum,.trial => .scratch 4 | .sum,.out => .subtotal
  | .core,.left => .subtotal | .core,.right => .three | .core,.trial => .scratch 4 | .core,.out => .core
  | .pad,.left => .size | .pad,.right => .core | .pad,.trial => .padTrial | .pad,.out => .padding
  | .key,.left => .order | .key,.right => .one | .key,.trial => .keyTrial | .key,.out => .key
def litSlot : LitStage → SpanWordTransformTM2.Bank → Bank
  | _,.save => .scratch 0 | _,.rev => .scratch 1
  | .three,.src => .subtotal | .three,.out => .three
  | .one,.src => .order | .one,.out => .one

def wireLayout : Layout SqrtSquareWireTM2.Alphabet Alphabet :=
  ⟨⟨wireSlot,by intro a b h; cases a <;> cases b <;> simp_all [wireSlot]⟩,fun _ => Equiv.refl Bool⟩
def mulLayout : Layout MultiplicationTM2.Alphabet Alphabet :=
  ⟨⟨mulSlot,by
    intro a b h
    cases a <;> cases b <;> try {simp_all [mulSlot]; done}
    all_goals rename_i k; cases k <;> try {simp_all [mulSlot]; done}
    all_goals rename_i k; cases k <;> simp_all [mulSlot]⟩,fun _ => Equiv.refl Bool⟩
def pairLayout (m : PairStage) : Layout RecipeBinaryPairArithmeticTM2.Alphabet Alphabet :=
  ⟨⟨pairSlot m,by intro a b h; cases m <;> cases a <;> cases b <;> simp_all [pairSlot]⟩,fun _ => Equiv.refl Bool⟩
def litLayout (m : LitStage) : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨litSlot m,by intro a b h; cases m <;> cases a <;> cases b <;> simp_all [litSlot]⟩,fun _ => Equiv.refl Bool⟩

def pairMode : PairStage → RecipeBinaryPairArithmetic.Mode
  | .sum | .core => .plus | .pad | .key => .minus
def literalValue : LitStage → Fin 32
  | .three => 3 | .one => 1
def pairStart (m : PairStage) : Phase := .pair m (.packet (pairMode m) (.left,false))
def litStart (m : LitStage) : Phase := .literal m (.take (.literal (literalValue m)))
def pairNext : PairStage → Phase
  | .sum => litStart .three | .core => pairStart .pad | .pad => litStart .one | .key => .done
def litNext : LitStage → Phase
  | .three => pairStart .core | .one => pairStart .key
def machine : Phase → Stmt
  | .wire p => relocate wireLayout Phase.wire (fun _ => .mul (.initRead,.done)) (SqrtSquareWireTM2.machine p)
  | .mul p => relocate mulLayout Phase.mul (fun _ => pairStart .sum) (MultiplicationTM2.machine p)
  | .pair m p => relocate (pairLayout m) (Phase.pair m) (fun _ => pairNext m) (RecipeBinaryPairArithmeticTM2.machine p)
  | .literal m p => relocate (litLayout m) (Phase.literal m) (fun _ => litNext m) (SpanWordTransformTM2.machine p)
  | .done => .halt

def owned (N r mult sq sum three core pt pad one kt key : List Bool) : Stacks
  | .size => N | .order => r | .multiplier => mult | .square => sq | .subtotal => sum
  | .three => three | .core => core | .padTrial => pt | .padding => pad
  | .one => one | .keyTrial => kt | .key => key | .scratch _ => []
def start (N r : List Bool) (v : Register) : Cfg :=
  ⟨some (.wire .read),v,owned N r [] [] [] [] [] [] [] [] [] []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | wire p => rw [machine,relocate_calls]; exact SqrtSquareWireTM2.stack_calls p
  | mul p => rw [machine,relocate_calls]; exact MultiplicationTM2.stack_calls p
  | pair m p => rw [machine,relocate_calls]; exact RecipeBinaryPairArithmeticTM2.stack_calls p
  | literal m p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | done => exact Nat.zero_le _

private theorem view {K : Type} (e : Layout (fun _ : K => Bool) Alphabet)
    (he : ∀ k, e.symbols k=Equiv.refl Bool) (s : Stacks) (k : K) :
    project e s k=s (e.slot k) := by simp [project,he]

private theorem link {K L : Type} [DecidableEq K] (e : Layout (fun _ : K => Bool) Alphabet)
    (he : ∀ k, e.symbols k=Equiv.refl Bool)
    (tag : L → Phase) (next : Register → Phase)
    (child : L → TM2.Stmt (fun _ : K => Bool) L Register)
    (hc : ∀ p, machine (tag p)=relocate e tag next (child p))
    {k : ℕ} {a : TM2.Cfg (fun _ : K => Bool) L Register} {v : Register} {t : K → List Bool}
    (h : Ticks (TM2.step child) k a ⟨none,v,t⟩)
    {b : Cfg} (hb : Related e tag next a b)
    (s : Stacks) (hs : ∀ j, t j=s (e.slot j))
    (hf : ∀ j, (∀ i, j≠e.slot i) → b.stk j=s j) :
    Ticks (TM2.step machine) k b ⟨some (next v),v,s⟩ := by
  obtain ⟨u,hu,hp,hfr⟩ := halt_to_next e tag next child machine hc h hb
  have ee : u=s := by
    funext j
    by_cases hj : ∃ i, j=e.slot i
    · obtain ⟨i,rfl⟩ := hj
      have hh := congrFun hp i
      rw [view e he] at hh
      exact hh.trans (hs i)
    · exact (hfr j (fun i eq => hj ⟨i,eq⟩)).trans (hf j (fun i eq => hj ⟨i,eq⟩))
  rwa [ee] at hu

theorem encoded_shape {w N r : ℕ} (hN : N<2^w) (hf : r*r+r+3≤N) (v : Register) :
    let p := N-(r*r+r+3)
    ∃ k≤RecipeSquareShapeMachine.price w+3, ∃ z,
      Ticks (TM2.step machine) k (start (bits w N) (bits w r) v)
        ⟨none,z,owned (bits w N) (bits w r) [] (bits w (r*r)) (bits w (r*r+r))
          (bits w 3) (bits w (r*r+r+3)) (bits w p) (bits w p) (bits w 1)
          (bits w (if r<1 then r else r-1)) (bits w (r-1))⟩ := by
  intro p
  let A := bits w N
  let R := bits w r
  let S := bits w (r*r)
  let U := bits w (r*r+r)
  let B := bits w 3
  let C := bits w (r*r+r+3)
  let P := bits w p
  let O := bits w 1
  let T := bits w (if r<1 then r else r-1)
  let K := bits w (r-1)
  have hr : r<2^w := by omega
  have hsq : r*r<2^w := by omega
  have hsum : r*r+r<2^w := by omega
  have hc := hf.trans_lt hN
  have h1 : 1<2^w := by omega
  let s0 := owned A R [] [] [] [] [] [] [] [] [] []
  let s1 := owned A R R.reverse [] [] [] [] [] [] [] [] []
  let s2 := owned A R [] S [] [] [] [] [] [] [] []
  let s3 := owned A R [] S U [] [] [] [] [] [] []
  let s4 := owned A R [] S U B [] [] [] [] [] []
  let s5 := owned A R [] S U B C [] [] [] [] []
  let s6 := owned A R [] S U B C P P [] [] []
  let s7 := owned A R [] S U B C P P O [] []
  let s8 := owned A R [] S U B C P P O T K
  obtain ⟨k1,h1k,z1,t1⟩ := SqrtSquareWireTM2.encoded_wire R v
  obtain ⟨k2,h2k,z2,t2⟩ := MultiplicationTM2.encoded_product w r r hr hr hsq z1
  obtain ⟨k3,h3k,z3,t3⟩ := RecipeBinaryPairArithmeticTM2.encoded_plus hsum z2
  obtain ⟨k4,h4k,z4,t4⟩ := SpanWordTransformTM2.encoded_literal 3 U z3
  obtain ⟨k5,h5k,z5,t5⟩ := RecipeBinaryPairArithmeticTM2.encoded_plus hc z4
  obtain ⟨k6,h6k,z6,t6⟩ := RecipeBinaryPairArithmeticTM2.encoded_minus hN hc z5
  simp only [show ¬N<r*r+r+3 from Nat.not_lt_of_ge hf,ite_false] at t6
  obtain ⟨k7,h7k,z7,t7⟩ := SpanWordTransformTM2.encoded_literal 1 R z6
  have hUl : U.length=w := bits_length _ _
  have hRl : R.length=w := bits_length _ _
  rw [hUl] at t4
  rw [hRl] at t7
  obtain ⟨k8,h8k,z8,t8⟩ := RecipeBinaryPairArithmeticTM2.encoded_minus hr h1 z7
  have e1 := link wireLayout (fun _ => rfl) Phase.wire (fun _ => .mul (.initRead,.done))
    SqrtSquareWireTM2.machine (fun _ => rfl) t1
    (b := start A R v) (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl) s1
    (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .reverse rfl))
  have e2 := link mulLayout (fun _ => rfl) Phase.mul (fun _ => pairStart .sum)
    MultiplicationTM2.machine (fun _ => rfl) t2
    (b := ⟨some (.mul (.initRead,.done)),z1,s1⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> first | rfl | (rename_i j; cases j <;> rfl)) s2
    (by intro j; cases j <;> first | rfl | (rename_i j; cases j <;> rfl))
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .multiplier rfl) | exact False.elim (hj .accumulator rfl))

  have e3 := link (pairLayout .sum) (fun _ => rfl) (Phase.pair .sum) (fun _ => pairNext .sum)
    RecipeBinaryPairArithmeticTM2.machine (fun _ => rfl) t3
    (b := ⟨some (pairStart .sum),z2,s2⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl) s3
    (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .out rfl))
  have e4 := link (litLayout .three) (fun _ => rfl) (Phase.literal .three) (fun _ => litNext .three)
    SpanWordTransformTM2.machine (fun _ => rfl) t4
    (b := ⟨some (litStart .three),z3,s3⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl) s4
    (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .out rfl))
  have e5 := link (pairLayout .core) (fun _ => rfl) (Phase.pair .core) (fun _ => pairNext .core)
    RecipeBinaryPairArithmeticTM2.machine (fun _ => rfl) t5
    (b := ⟨some (pairStart .core),z4,s4⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl) s5
    (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .out rfl))
  have e6 := link (pairLayout .pad) (fun _ => rfl) (Phase.pair .pad) (fun _ => pairNext .pad)
    RecipeBinaryPairArithmeticTM2.machine (fun _ => rfl) t6
    (b := ⟨some (pairStart .pad),z5,s5⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl) s6
    (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .out rfl) | exact False.elim (hj .trial rfl))
  have e7 := link (litLayout .one) (fun _ => rfl) (Phase.literal .one) (fun _ => litNext .one)
    SpanWordTransformTM2.machine (fun _ => rfl) t7
    (b := ⟨some (litStart .one),z6,s6⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl) s7
    (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .out rfl))
  have e8 := link (pairLayout .key) (fun _ => rfl) (Phase.pair .key) (fun _ => pairNext .key)
    RecipeBinaryPairArithmeticTM2.machine (fun _ => rfl) t8
    (b := ⟨some (pairStart .key),z7,s7⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl) s8
    (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .out rfl) | exact False.elim (hj .trial rfl))
  simp [R,bits_length] at h1k h7k
  simp [U,bits_length] at h4k
  refine ⟨k1+k2+k3+k4+k5+k6+k7+k8+1,by unfold RecipeSquareShapeMachine.price; omega,z8,?_⟩
  exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join e1 e2) e3) e4) e5) e6) e7) e8) (ticks_one rfl)

end Patience.Orders.Query.RecipeSquareShapeTM2
