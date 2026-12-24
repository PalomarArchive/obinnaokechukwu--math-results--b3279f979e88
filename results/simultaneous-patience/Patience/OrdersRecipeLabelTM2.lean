module
public import Patience.OrdersRecipePairConditionalTM2
public import Patience.OrdersRecipeGridAddressTM2
public import Patience.OrdersRecipeLabelMachine

/-! # Actual numbered-action prefix and conditional tail with physical addresses.
The six finite label kinds remain in control until the outer caller takes
the selected bank owner. The grid path runs the actual canonical divider. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeLabelTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | index | order | square | padding | zero | zeroTrial | one | oneTrial | two | offsetTrial |
  offset | gridTrial | pinTrial | padTrial | row | group | dividend | scratch (i : Fin 6)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipeLengthTM2.Register
abbrev Stacks := Bank → List Bool
inductive Lit | zero | one | two deriving DecidableEq, Repr, Fintype
inductive Test | zero | one | grid | pin | pad deriving DecidableEq, Repr, Fintype
inductive Kind | outside | left | grid | pin | pad | right deriving DecidableEq, Repr, Fintype
inductive Phase
  | literal (m : Lit) (p : SpanWordTransformTM2.Phase)
  | test (m : Test) (p : RecipePairConditionalTM2.Phase)
  | subtract (p : RecipeBinaryPairArithmeticTM2.Phase)
  | divide (p : RecipeGridAddressTM2.Phase)
  | done (k : Kind) | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def litSlot : Lit → SpanWordTransformTM2.Bank → Bank
  | _,.src => .index | _,.save => .scratch 0 | _,.rev => .scratch 1
  | .zero,.out => .zero | .one,.out => .one | .two,.out => .two
def testSlot : Test → RecipePairConditionalTM2.Bank → Bank
  | _,.saveL => .scratch 0 | _,.saveR => .scratch 1 | _,.rev => .scratch 2 | _,.packet => .scratch 3 | _,.out => .scratch 4
  | .zero,.left => .zero | .zero,.right => .index | .zero,.trial => .zeroTrial
  | .one,.left => .one | .one,.right => .index | .one,.trial => .oneTrial
  | .grid,.left => .offset | .grid,.right => .square | .grid,.trial => .gridTrial
  | .pin,.left => .gridTrial | .pin,.right => .order | .pin,.trial => .pinTrial
  | .pad,.left => .pinTrial | .pad,.right => .padding | .pad,.trial => .padTrial
def subSlot : RecipeBinaryPairArithmeticTM2.Bank → Bank
  | .left => .index | .right => .two | .saveL => .scratch 0 | .saveR => .scratch 1 | .rev => .scratch 2
  | .packet => .scratch 3 | .trial => .offsetTrial | .out => .offset
def divSlot : RecipeGridAddressTM2.Bank → Bank
  | .offset => .offset | .order => .order | .row => .row | .group => .group
  | .dividend => .dividend
  | .scratch i => .scratch i

def litLayout (m : Lit) : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨litSlot m,by intro a b h;cases m <;> cases a <;> cases b <;> simp_all [litSlot]⟩,fun _ => Equiv.refl Bool⟩
def testLayout (m : Test) : Layout RecipePairConditionalTM2.Alphabet Alphabet :=
  ⟨⟨testSlot m,by intro a b h;cases m <;> cases a <;> cases b <;> simp_all [testSlot]⟩,fun _ => Equiv.refl Bool⟩
def subLayout : Layout RecipeBinaryPairArithmeticTM2.Alphabet Alphabet :=
  ⟨⟨subSlot,by intro a b h;cases a <;> cases b <;> simp_all [subSlot]⟩,fun _ => Equiv.refl Bool⟩
def divLayout : Layout RecipeGridAddressTM2.Alphabet Alphabet :=
  ⟨⟨divSlot,by intro a b h;cases a <;> cases b <;> simp_all [divSlot]⟩,fun _ => Equiv.refl Bool⟩

def litValue : Lit → Fin 32 | .zero => 0 | .one => 1 | .two => 2
def litStart (m : Lit) : Phase := .literal m (.take (.literal (litValue m)))
def testStart (m : Test) : Phase := .test m (.packet (.left,false))
def subStart : Phase := .subtract (.packet .minus (.left,false))
def litNext : Lit → Phase | .zero => testStart .zero | .one => testStart .one | .two => subStart
def testNext : Test → Register → Phase
  | .zero,some true => .done .outside | .zero,some false => litStart .one
  | .one,some true => .done .left | .one,some false => litStart .two
  | .grid,some true => testStart .pin | .grid,some false => .divide (.wire .read)
  | .pin,some true => testStart .pad | .pin,some false => .done .pin
  | .pad,some true => .done .right | .pad,some false => .done .pad
  | _,none => .invalid
def machine : Phase → Stmt
  | .literal m p => relocate (litLayout m) (Phase.literal m) (fun _ => litNext m) (SpanWordTransformTM2.machine p)
  | .test m p => relocate (testLayout m) (Phase.test m) (testNext m) (RecipePairConditionalTM2.machine p)
  | .subtract p => relocate subLayout Phase.subtract (fun _ => testStart .grid) (RecipeBinaryPairArithmeticTM2.machine p)
  | .divide p => relocate divLayout Phase.divide (fun _ => .done .grid) (RecipeGridAddressTM2.machine p)
  | .done _ | .invalid => .halt

def owned (i r rr p z zt o ot t st s gt pt dt row group : List Bool) : Stacks
  | .index => i | .order => r | .square => rr | .padding => p
  | .zero => z | .zeroTrial => zt | .one => o | .oneTrial => ot | .two => t | .offsetTrial => st
  | .offset => s | .gridTrial => gt | .pinTrial => pt | .padTrial => dt
  | .row => row | .group => group | .dividend | .scratch _ => []
def start (r rr p i : List Bool) (v : Register) : Cfg :=
  ⟨some (litStart .zero),v,owned i r rr p [] [] [] [] [] [] [] [] [] [] [] []⟩
def action (k : Kind) (s : Stacks) : RecipeLabelMachine.Encoded :=
  match k with
  | .outside => .outside | .left => .left | .right => .right
  | .grid => .grid (s .row) (s .group) | .pin => .pin (s .gridTrial) | .pad => .pad (s .pinTrial)

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | literal m p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | test m p => rw [machine,relocate_calls]; exact RecipePairConditionalTM2.stack_calls p
  | subtract p => rw [machine,relocate_calls]; exact RecipeBinaryPairArithmeticTM2.stack_calls p
  | divide p => rw [machine,relocate_calls]; exact RecipeGridAddressTM2.stack_calls p
  | _ => exact Nat.zero_le _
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


theorem encoded_label {w r rr p i : ℕ} (hr0 : 0<r) (hr : r<2^w) (hrr : rr<2^w)
    (hp : p<2^w) (hi : i < 2^w) (hw : 2<2^w) (v : Register) :
    ∃ k≤RecipeLabelMachine.price w, ∃ z kind banks,
      Ticks (TM2.step machine) k (start (bits w r) (bits w rr) (bits w p) (bits w i) v)
        ⟨some (.done kind),z,banks⟩ ∧
      action kind banks=RecipeLabelMachine.encode w (labelRun w r rr p i).1 := by
  rw [←RecipeLabelMachine.sourceOutput_eq hr hi hw]
  let I := bits w i
  let R := bits w r
  let S := bits w rr
  let P := bits w p
  let Z := bits w 0
  let O := bits w 1
  let T := bits w 2
  let D := bits w (if 1 < i then 1 else 1-i)
  let X := bits w (i-2)
  let s1 := owned I R S P Z [] [] [] [] [] [] [] [] [] [] []
  let s2 := owned I R S P Z Z [] [] [] [] [] [] [] [] [] []
  let s3 := owned I R S P Z Z O [] [] [] [] [] [] [] [] []
  let s4 := owned I R S P Z Z O D [] [] [] [] [] [] [] []
  let s5 := owned I R S P Z Z O D T [] [] [] [] [] [] []
  let s6 := owned I R S P Z Z O D T X X [] [] [] [] []
  have h0 : 0<2^w := by omega
  have h1 : 1<2^w := by omega
  have hI : I.length=w := bits_length _ _
  have hs : i-2<2^w := by omega
  obtain ⟨k1,hk1,z1,t1⟩ := SpanWordTransformTM2.encoded_literal 0 I v
  rw [hI] at t1 hk1
  have e1 := link (litLayout .zero) (fun _ => rfl) (Phase.literal .zero) (fun _ => litNext .zero)
    SpanWordTransformTM2.machine (fun _ => rfl) t1 (b := start R S P I v)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
    s1 (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .out rfl))
  obtain ⟨k2,hk2,t2⟩ := RecipePairConditionalTM2.encoded_conditional h0 hi z1
  have ez : (if 0 < i then 0 else 0-i)=0 := by split <;> omega
  rw [ez] at t2
  have e2 := link (testLayout .zero) (fun _ => rfl) (Phase.test .zero) (testNext .zero)
    RecipePairConditionalTM2.machine (fun _ => rfl) t2 (b := ⟨some (testStart .zero),z1,s1⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
    s2 (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .trial rfl))
  by_cases hz : i≤0
  · simp only [hz,decide_true,testNext] at e2
    refine ⟨k1+k2,by unfold RecipeLabelMachine.price RecipeLabelMachine.branchPrice RecipeLabelPrefixMachine.price RecipeLabelBranchesMachine.price RecipeGridAddressMachine.price; omega,
      some true,.outside,s2,ticks_join e1 e2,?_⟩
    simp [action,RecipeLabelMachine.sourceOutput,RecipeLabelPrefixMachine.sourcePrefix,conditional_spec h0 hi,hz]
  have hz' : decide (i≤0)=false := decide_eq_false hz
  rw [hz'] at e2
  obtain ⟨k3,hk3,z3,t3⟩ := SpanWordTransformTM2.encoded_literal 1 I (some false)
  rw [hI] at t3 hk3
  have e3 := link (litLayout .one) (fun _ => rfl) (Phase.literal .one) (fun _ => litNext .one)
    SpanWordTransformTM2.machine (fun _ => rfl) t3 (b := ⟨some (litStart .one),some false,s2⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
    s3 (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .out rfl))
  obtain ⟨k4,hk4,t4⟩ := RecipePairConditionalTM2.encoded_conditional h1 hi z3
  have e4 := link (testLayout .one) (fun _ => rfl) (Phase.test .one) (testNext .one)
    RecipePairConditionalTM2.machine (fun _ => rfl) t4 (b := ⟨some (testStart .one),z3,s3⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
    s4 (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .trial rfl))
  by_cases ho : i≤1
  · simp only [ho,decide_true,testNext] at e4
    refine ⟨k1+k2+k3+k4,by unfold RecipeLabelMachine.price RecipeLabelMachine.branchPrice RecipeLabelPrefixMachine.price RecipeLabelBranchesMachine.price RecipeGridAddressMachine.price; omega,
      some true,.left,s4,ticks_join (ticks_join (ticks_join e1 e2) e3) e4,?_⟩
    simp [action,RecipeLabelMachine.sourceOutput,RecipeLabelPrefixMachine.sourcePrefix,conditional_spec h0 hi,conditional_spec h1 hi,hz,ho]
  rw [decide_eq_false ho] at e4
  obtain ⟨k5,hk5,z5,t5⟩ := SpanWordTransformTM2.encoded_literal 2 I (some false)
  rw [hI] at t5 hk5
  have e5 := link (litLayout .two) (fun _ => rfl) (Phase.literal .two) (fun _ => litNext .two)
    SpanWordTransformTM2.machine (fun _ => rfl) t5 (b := ⟨some (litStart .two),some false,s4⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
    s5 (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .out rfl))
  obtain ⟨k6,hk6,z6,t6⟩ := RecipeBinaryPairArithmeticTM2.encoded_minus hi hw z5
  simp only [show ¬i < 2 by omega,ite_false] at t6
  have e6 := link subLayout (fun _ => rfl) Phase.subtract (fun _ => testStart .grid)
    RecipeBinaryPairArithmeticTM2.machine (fun _ => rfl) t6 (b := ⟨some subStart,z5,s5⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
    s6 (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .trial rfl) | exact False.elim (hj .out rfl))
  have base := ticks_join (ticks_join (ticks_join (ticks_join (ticks_join e1 e2) e3) e4) e5) e6
  let g := if i-2 < rr then i-2 else i-2-rr
  let G := bits w g
  let s7 := owned I R S P Z Z O D T X X G [] [] [] []
  obtain ⟨k7,hk7,t7⟩ := RecipePairConditionalTM2.encoded_conditional hs hrr z6
  have e7 := link (testLayout .grid) (fun _ => rfl) (Phase.test .grid) (testNext .grid)
    RecipePairConditionalTM2.machine (fun _ => rfl) t7 (b := ⟨some (testStart .grid),z6,s6⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
    s7 (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .trial rfl))
  by_cases hg : rr ≤ i-2
  · rw [decide_eq_true hg] at e7
    have hgfit : g<2^w := by dsimp [g]; split <;> omega
    let h := if g < r then g else g-r
    let H := bits w h
    let s8 := owned I R S P Z Z O D T X X G H [] [] []
    obtain ⟨k8,hk8,t8⟩ := RecipePairConditionalTM2.encoded_conditional hgfit hr (some true)
    have e8 := link (testLayout .pin) (fun _ => rfl) (Phase.test .pin) (testNext .pin)
      RecipePairConditionalTM2.machine (fun _ => rfl) t8 (b := ⟨some (testStart .pin),some true,s7⟩)
      (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
      s8 (by intro j; cases j <;> rfl)
      (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .trial rfl))
    by_cases hpin : r ≤ g
    · rw [decide_eq_true hpin] at e8
      have hhfit : h<2^w := by dsimp [h]; split <;> omega
      let J := bits w (if h < p then h else h-p)
      let s9 := owned I R S P Z Z O D T X X G H J [] []
      obtain ⟨k9,hk9,t9⟩ := RecipePairConditionalTM2.encoded_conditional hhfit hp (some true)
      have e9 := link (testLayout .pad) (fun _ => rfl) (Phase.test .pad) (testNext .pad)
        RecipePairConditionalTM2.machine (fun _ => rfl) t9 (b := ⟨some (testStart .pad),some true,s8⟩)
        (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
        s9 (by intro j; cases j <;> rfl)
        (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .trial rfl))
      by_cases hpad : p ≤ h
      · rw [decide_eq_true hpad] at e9
        refine ⟨k1+k2+k3+k4+k5+k6+k7+k8+k9,by unfold RecipeLabelMachine.price RecipeLabelMachine.branchPrice RecipeLabelPrefixMachine.price RecipeLabelBranchesMachine.price RecipeGridAddressMachine.price; omega,
          some true,.right,s9,ticks_join (ticks_join (ticks_join base e7) e8) e9,?_⟩
        simp [action,RecipeLabelMachine.sourceOutput,RecipeLabelPrefixMachine.sourcePrefix,
          conditional_spec h0 hi,conditional_spec h1 hi,hz,ho,minusW_spec hi hw,value_bits hs,
          RecipeLabelBranchesMachine.sourceBranches,conditional_spec hs hrr,hg,←show g=(if i-2 < rr then i-2 else i-2-rr) from rfl,
          conditional_spec hgfit hr,hpin,←show h=(if g < r then g else g-r) from rfl,conditional_spec hhfit hp,hpad,RecipeLabelMachine.tailOutput]
      · rw [decide_eq_false hpad] at e9
        refine ⟨k1+k2+k3+k4+k5+k6+k7+k8+k9,by unfold RecipeLabelMachine.price RecipeLabelMachine.branchPrice RecipeLabelPrefixMachine.price RecipeLabelBranchesMachine.price RecipeGridAddressMachine.price; omega,
          some false,.pad,s9,ticks_join (ticks_join (ticks_join base e7) e8) e9,?_⟩
        simp [action,s9,owned,H,RecipeLabelMachine.sourceOutput,RecipeLabelPrefixMachine.sourcePrefix,
          conditional_spec h0 hi,conditional_spec h1 hi,hz,ho,minusW_spec hi hw,value_bits hs,
          RecipeLabelBranchesMachine.sourceBranches,conditional_spec hs hrr,hg,←show g=(if i-2 < rr then i-2 else i-2-rr) from rfl,
          conditional_spec hgfit hr,hpin,←show h=(if g < r then g else g-r) from rfl,conditional_spec hhfit hp,hpad,RecipeLabelMachine.tailOutput]
    · rw [decide_eq_false hpin] at e8
      refine ⟨k1+k2+k3+k4+k5+k6+k7+k8,by unfold RecipeLabelMachine.price RecipeLabelMachine.branchPrice RecipeLabelPrefixMachine.price RecipeLabelBranchesMachine.price RecipeGridAddressMachine.price; omega,
        some false,.pin,s8,ticks_join (ticks_join base e7) e8,?_⟩
      simp [action,s8,owned,G,RecipeLabelMachine.sourceOutput,RecipeLabelPrefixMachine.sourcePrefix,
        conditional_spec h0 hi,conditional_spec h1 hi,hz,ho,minusW_spec hi hw,value_bits hs,
        RecipeLabelBranchesMachine.sourceBranches,conditional_spec hs hrr,hg,←show g=(if i-2 < rr then i-2 else i-2-rr) from rfl,
        conditional_spec hgfit hr,hpin,RecipeLabelMachine.tailOutput]
  · rw [decide_eq_false hg] at e7
    let Q := bits w ((i-2)/r)
    let U := bits w ((i-2)%r)
    let s8 := owned I R S P Z Z O D T X X G [] [] Q U
    obtain ⟨k8,hk8,t8⟩ := RecipeGridAddressTM2.encoded_grid hs hr hr0 (some false)
    have e8 := link divLayout (fun _ => rfl) Phase.divide (fun _ => Phase.done .grid)
      RecipeGridAddressTM2.machine (fun _ => rfl) t8 (b := ⟨some (.divide (.wire .read)),some false,s7⟩)
      (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
      s8 (by intro j; cases j <;> rfl)
      (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .row rfl) | exact False.elim (hj .group rfl))
    refine ⟨k1+k2+k3+k4+k5+k6+k7+k8,by unfold RecipeLabelMachine.price RecipeLabelMachine.branchPrice RecipeLabelPrefixMachine.price RecipeLabelBranchesMachine.price RecipeGridAddressMachine.price at *; omega,
      none,.grid,s8,ticks_join (ticks_join base e7) e8,?_⟩
    simp [action,s8,owned,Q,U,RecipeLabelMachine.sourceOutput,RecipeLabelPrefixMachine.sourcePrefix,
      conditional_spec h0 hi,conditional_spec h1 hi,hz,ho,minusW_spec hi hw,value_bits hs,
      RecipeLabelBranchesMachine.sourceBranches,conditional_spec hs hrr,hg,RecipeLabelMachine.tailOutput,value_bits hr,pairAddress_spec hs hr0 hr]

end Patience.Orders.Query.RecipeLabelTM2
