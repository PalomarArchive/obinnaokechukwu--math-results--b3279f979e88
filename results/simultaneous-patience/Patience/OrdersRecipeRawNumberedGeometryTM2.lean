module
public import Patience.OrdersRecipeRawGeometryOperandsTM2
public import Patience.OrdersRecipeNumberedGeometryTM2

/-! # Actual prepared rectangle geometry and encoded game-input owners.
The minimum/maximum choice selects a static bank embedding, never a
data-dependent copy of a word. The quantum and other dimension banks
remain untouched during numbering. The prepared factor stream can be
framed by the ordinary stack linker. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeRawNumberedGeometryTM2
open Turing Patience.Orders.Binary StackLinker Patience.TourBorder
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev K := RecipeLabelTM2.Kind
inductive Bank
  | raw (b : RecipeRawGeometryOperandsTM2.Bank)
  | numbered (b : RecipeNumberedGeometryTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipeLengthTM2.Register
abbrev Stacks := Bank → List Bool
inductive Phase
  | operands (p : RecipeRawGeometryOperandsTM2.Phase)
  | number (b : Bool) (p : RecipeNumberedGeometryTM2.Phase)
  | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def rawLayout : Layout RecipeRawGeometryOperandsTM2.Alphabet Alphabet :=
  ⟨⟨Bank.raw,fun _ _ h => Bank.raw.inj h⟩,fun _ => Equiv.refl Bool⟩

def numberSlot (b : Bool) : RecipeNumberedGeometryTM2.Bank → Bank
  | .shape .size => .raw (RecipeRawGeometryOperandsTM2.sizeBank b)
  | .shape .order => .raw .order
  | .label false .index => .raw .i
  | .label true .index => .raw .j
  | k => .numbered k

def numberBack (_b : Bool) : Bank → RecipeNumberedGeometryTM2.Bank
  | .raw .order => .shape .order
  | .raw .i => .label false .index
  | .raw .j => .label true .index
  | .raw _ => .shape .size
  | .numbered k => k

theorem number_leftInverse (b : Bool) : Function.LeftInverse (numberBack b) (numberSlot b) := by
  intro k
  cases k with
  | shape k => cases b <;> cases k <;> rfl
  | copies k => rfl
  | label c k => cases c <;> cases k <;> rfl

def numberLayout (b : Bool) : Layout RecipeNumberedGeometryTM2.Alphabet Alphabet :=
  ⟨⟨numberSlot b,(number_leftInverse b).injective⟩,fun _ => Equiv.refl Bool⟩

def next : Register → Phase
  | some b => .number b (.shape (.wire .read))
  | none => .invalid

def machine : Phase → Stmt
  | .operands p => relocate rawLayout Phase.operands next (RecipeRawGeometryOperandsTM2.machine p)
  | .number b p => relocate (numberLayout b) (Phase.number b) (fun _ => .invalid) (RecipeNumberedGeometryTM2.machine p)
  | .invalid => .halt

def start (m n r q i j : List Bool) (v : Register) : Cfg :=
  ⟨some (.operands (.compare (.left false))),v,fun
    | .raw k => RecipeRawGeometryOperandsTM2.owned m n r q i j [] k
    | .numbered _ => []⟩

def rowAction (b : Bool) (k : K) (s : Stacks) : RecipeLabelMachine.Encoded :=
  RecipeNumberedGeometryTM2.rowAction k (fun j => s (numberSlot b j))
def colAction (b : Bool) (k : K) (s : Stacks) : RecipeLabelMachine.Encoded :=
  RecipeNumberedGeometryTM2.colAction k (fun j => s (numberSlot b j))

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | operands p => rw [machine,relocate_calls]; exact RecipeRawGeometryOperandsTM2.stack_calls p
  | number b p => rw [machine,relocate_calls]; exact RecipeNumberedGeometryTM2.stack_calls p
  | invalid => exact Nat.zero_le _

private theorem view {K : Type} (e : Layout (fun _ : K => Bool) Alphabet)
    (he : ∀ k, e.symbols k=Equiv.refl Bool) (s : Stacks) (k : K) :
    project e s k=s (e.slot k) := by simp [project,he]

theorem encoded_game_input {u w m n r : ℕ} (hm : m<2^u) (hn : n<2^u) (hrw : r<2^w)
    (hr : 0<r) (hf : r*r+r+3≤min m n) (q : List Bool) (hq : q.length=u)
    (i j : Fin (min m n)) (v : Register) :
    let N := min m n
    let p := RecipeNumberedGeometryMachine.pads N r
    ∃ k≤RecipeRawGeometryOperandsMachine.price u w+RecipeNumberedGeometryMachine.price u+3,
      ∃ z flag a b s,
      Ticks (TM2.step machine) k (start (bits u m) (bits u n) (bits w r) q (bits u i) (bits u j) v)
        ⟨some (.number flag (.done a b)),z,s⟩ ∧
      s (.raw .order)=bits u r ∧ s (.raw .q)=q ∧
      s (.raw (RecipeRawGeometryOperandsTM2.otherBank flag))=bits u (max m n) ∧
      rowAction flag a s=RecipeLabelMachine.encode u (rawAction ((actionIndex (r-1) p).symm
        (i.cast (RecipeNumberedGeometryMachine.exact_size hr hf).symm))) ∧
      colAction flag b s=RecipeLabelMachine.encode u (rawAction ((actionIndex (r-1) p).symm
        (j.cast (RecipeNumberedGeometryMachine.exact_size hr hf).symm))) := by
  intro N p
  let M := bits u m
  let D := bits u n
  let R := bits w r
  let I := bits u i
  let J := bits u j
  have hN : N<2^u := (Nat.min_le_left m n).trans_lt hm
  obtain ⟨k1,hk1,f,t1,hsize,hother⟩ := RecipeRawGeometryOperandsTM2.encoded_operands hm hn hrw q hq I J v
  obtain ⟨s1,e1,hp1,hf1⟩ := halt_to_next rawLayout Phase.operands next
    RecipeRawGeometryOperandsTM2.machine machine (fun _ => rfl) t1
    (b := start M D R q I J v) (by
      refine ⟨rfl,rfl,?_⟩; funext k; rw [view _ (fun _ => rfl)]; cases k <;> rfl)
  have hraw (b : RecipeRawGeometryOperandsTM2.Bank) : s1 (.raw b)=
      RecipeRawGeometryOperandsTM2.owned M D [] q I J (bits u r) b := by
    have h := congrFun hp1 b
    rw [view _ (fun _ => rfl)] at h
    exact h
  have hnum (b : RecipeNumberedGeometryTM2.Bank) : s1 (.numbered b)=[] :=
    hf1 _ (by intro k; exact Bank.noConfusion)
  obtain ⟨k2,hk2,z,a,b,s,t2,ho,ha,hb⟩ := RecipeNumberedGeometryTM2.encoded_geometry hr hN hf i j (some f)
  have hin : Related (numberLayout f) (Phase.number f) (fun _ => Phase.invalid)
      (RecipeNumberedGeometryTM2.start (bits u N) (bits u r) I J (some f))
      ⟨some (next (some f)),some f,s1⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [view _ (fun _ => rfl)]
    change s1 (numberSlot f k)=_
    cases k with
    | shape k =>
      cases k
      case size => exact (hraw _).trans hsize
      case order => exact hraw .order
      all_goals rw [show numberSlot f (.shape _) = .numbered (.shape _) from rfl,hnum]; rfl
    | copies k => rw [show numberSlot f (.copies k)=.numbered (.copies k) from rfl,hnum]; rfl
    | label c k =>
      cases c <;> cases k <;> first
        | (change s1 (.raw _) = _; rw [hraw]; rfl)
        | (change s1 (.numbered _) = _; rw [hnum]; rfl)
  obtain ⟨d,e2,hp2,hf2⟩ := relocate_run (numberLayout f) (Phase.number f) (fun _ => Phase.invalid)
    RecipeNumberedGeometryTM2.machine machine (fun _ => rfl) t2 hin
  obtain ⟨l',v',s'⟩ := d
  obtain ⟨hl,hv,hs⟩ := hp2
  change l'=some (.number f (.done a b)) at hl
  change v'=z at hv
  subst l'
  subst v'
  have hview : (fun k => s' (numberSlot f k))=s := by
    funext k
    have h := congrFun hs k
    rw [view _ (fun _ => rfl)] at h
    exact h
  have hq' : s' (.raw .q)=q := by
    have e : s' (.raw .q)=s1 (.raw .q) := hf2 _ (by
      intro k
      cases k with
      | shape k => cases f <;> cases k <;> first | exact Bank.noConfusion | decide
      | copies k => exact Bank.noConfusion
      | label c k => cases f <;> cases c <;> cases k <;> first | exact Bank.noConfusion | decide)
    exact e.trans (hraw .q)
  have hm' : s' (.raw (RecipeRawGeometryOperandsTM2.otherBank f))=bits u (max m n) := by
    have e : s' (.raw (RecipeRawGeometryOperandsTM2.otherBank f))=s1 (.raw (RecipeRawGeometryOperandsTM2.otherBank f)) :=
      hf2 _ (by
        intro k
        cases k with
        | shape k => cases f <;> cases k <;> first | exact Bank.noConfusion | decide
        | copies k => exact Bank.noConfusion
        | label c k => cases f <;> cases c <;> cases k <;> first | exact Bank.noConfusion | decide)
    exact e.trans ((hraw _).trans hother)
  refine ⟨k1+k2,by omega,z,f,a,b,s',ticks_join e1 e2,?_,hq',hm',?_,?_⟩
  · exact (congrFun hview (.shape .order)).trans ho
  · rw [rowAction,hview]; exact ha
  · rw [colAction,hview]; exact hb

end Patience.Orders.Query.RecipeRawNumberedGeometryTM2
