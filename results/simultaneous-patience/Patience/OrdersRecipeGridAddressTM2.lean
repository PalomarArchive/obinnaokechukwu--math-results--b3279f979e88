module
public import Patience.OrdersRecipeGridTransferTM2
public import Patience.OrdersSqrtSquareWireTM2
public import Patience.OrdersDivisionTM2

/-! # Actual grid address division and canonical output owners.
The source offset is restored; the divisor is widened, the original long
division runs, and both divisor and remainder have the high bit trimmed. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGridAddressTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | offset | order | dividend | row | group | scratch (i : Fin 6)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipeLengthTM2.Register
abbrev Stacks := Bank → List Bool
inductive Transfer | widen | remainder | order deriving DecidableEq, Repr, Fintype
inductive Phase
  | wire (p : SqrtSquareWireTM2.Phase)
  | transfer (m : Transfer) (p : RecipeGridTransferTM2.Phase)
  | divide (p : DivisionTM2.Phase)
  | done
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def wireSlot : SqrtSquareWireTM2.Bank → Bank
  | .source => .offset | .saved => .scratch 0 | .reverse => .dividend
def transferSlot : Transfer → RecipeGridTransferTM2.Bank → Bank
  | _,.temp => .scratch 0 | .widen,.original | .order,.original => .order | .remainder,.original => .group
def divSlot : DivisionTM2.Bank → Bank
  | .dividend => .dividend | .divisor => .order | .quotient => .row | .remainder => .group
  | .saved => .scratch 0 | .packet => .scratch 1
  | .inner .input => .scratch 2 | .inner .original => .scratch 3
  | .inner .difference => .scratch 4 | .inner .output => .scratch 5

def wireLayout : Layout SqrtSquareWireTM2.Alphabet Alphabet :=
  ⟨⟨wireSlot,by intro a b h;cases a <;> cases b <;> simp_all [wireSlot]⟩,fun _ => Equiv.refl Bool⟩
def transferLayout (m : Transfer) : Layout RecipeGridTransferTM2.Alphabet Alphabet :=
  ⟨⟨transferSlot m,by intro a b h;cases m <;> cases a <;> cases b <;> simp_all [transferSlot]⟩,fun _ => Equiv.refl Bool⟩
def divLayout : Layout DivisionTM2.Alphabet Alphabet :=
  ⟨⟨divSlot,by
    intro a b h
    cases a <;> cases b <;> try {simp_all [divSlot]; done}
    all_goals rename_i k; cases k <;> try {simp_all [divSlot]; done}
    all_goals rename_i k; cases k <;> simp_all [divSlot]⟩,fun _ => Equiv.refl Bool⟩
def transferStart (m : Transfer) : Phase := .transfer m (.read,match m with | .widen => true | _ => false)
def transferNext : Transfer → Phase
  | .widen => .divide (.initRead,.done) | .remainder => transferStart .order | .order => .done
def machine : Phase → Stmt
  | .wire p => relocate wireLayout Phase.wire (fun _ => transferStart .widen) (SqrtSquareWireTM2.machine p)
  | .transfer m p => relocate (transferLayout m) (Phase.transfer m) (fun _ => transferNext m) (RecipeGridTransferTM2.machine p)
  | .divide p => relocate divLayout Phase.divide (fun _ => transferStart .remainder) (DivisionTM2.machine p)
  | .done => .halt

def owned (x d v q r : List Bool) : Stacks
  | .offset => x | .order => d | .dividend => v | .row => q | .group => r | .scratch _ => []
def start (x d : List Bool) (v : Register) : Cfg := ⟨some (.wire .read),v,owned x d [] [] []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | wire p => rw [machine,relocate_calls]; exact SqrtSquareWireTM2.stack_calls p
  | transfer m p => rw [machine,relocate_calls]; exact RecipeGridTransferTM2.stack_calls p
  | divide p => rw [machine,relocate_calls]; exact DivisionTM2.stack_calls p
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

theorem encoded_grid {w x d : ℕ} (hx : x<2^w) (hd : d<2^w) (hd0 : 0<d) (v : Register) :
    ∃ k≤RecipeGridAddressMachine.price w+1, Ticks (TM2.step machine) k (start (bits w x) (bits w d) v)
      ⟨none,none,owned (bits w x) (bits w d) [] (bits w (x/d)) (bits w (x%d))⟩ := by
  let X := bits w x
  let D := bits w d
  let W := bits (w+1) d
  let Q := bits w (x/d)
  let R := bits w (x%d)
  let V := bits (w+1) (x%d)
  let s1 := owned X D X.reverse [] []
  let s2 := owned X W X.reverse [] []
  let s3 := owned X W [] Q V
  let s4 := owned X W [] Q R
  let s5 := owned X D [] Q R
  obtain ⟨k1,h1,z1,t1⟩ := SqrtSquareWireTM2.encoded_wire X v
  have t2 := RecipeGridTransferTM2.encoded_widen hd z1
  obtain ⟨k3,h3,z3,t3⟩ := DivisionTM2.encoded_division w x d hx hd hd0 none
  have t4 := RecipeGridTransferTM2.encoded_trim ((Nat.mod_lt x hd0).trans hd) z3
  have t5 := RecipeGridTransferTM2.encoded_trim hd none
  have e1 := link wireLayout (fun _ => rfl) Phase.wire (fun _ => transferStart .widen)
    SqrtSquareWireTM2.machine (fun _ => rfl) t1 (b := start X D v)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
    s1 (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .reverse rfl))
  have e2 := link (transferLayout .widen) (fun _ => rfl) (Phase.transfer .widen) (fun _ => transferNext .widen)
    RecipeGridTransferTM2.machine (fun _ => rfl) t2 (b := ⟨some (transferStart .widen),z1,s1⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
    s2 (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .original rfl))
  have e3 := link divLayout (fun _ => rfl) Phase.divide (fun _ => transferStart .remainder)
    DivisionTM2.machine (fun _ => rfl) t3 (b := ⟨some (transferNext .widen),none,s2⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> first | rfl | (rename_i j; cases j <;> rfl))
    s3 (by intro j; cases j <;> first | rfl | (rename_i j; cases j <;> rfl))
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .dividend rfl) | exact False.elim (hj .quotient rfl) | exact False.elim (hj .remainder rfl))
  have e4 := link (transferLayout .remainder) (fun _ => rfl) (Phase.transfer .remainder) (fun _ => transferNext .remainder)
    RecipeGridTransferTM2.machine (fun _ => rfl) t4 (b := ⟨some (transferStart .remainder),z3,s3⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
    s4 (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .original rfl))
  have e5 := link (transferLayout .order) (fun _ => rfl) (Phase.transfer .order) (fun _ => transferNext .order)
    RecipeGridTransferTM2.machine (fun _ => rfl) t5 (b := ⟨some (transferStart .order),none,s4⟩)
    (by refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
    s5 (by intro j; cases j <;> rfl)
    (by intro j hj; cases j <;> first | rfl | exact False.elim (hj .original rfl))
  simp [X,bits_length] at h1
  refine ⟨k1+(4*w+4)+k3+(4*w+6)+(4*w+6)+1,by unfold RecipeGridAddressMachine.price; omega,?_⟩
  exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_join e1 e2) e3) e4) e5) (ticks_one rfl)

end Patience.Orders.Query.RecipeGridAddressTM2
