module
public import Patience.OrdersRecipeTourFirstReadMachine
public import Patience.OrdersRecipeTourColumnTM2
public import Patience.OrdersRecipeTourFirstTM2

/-! # Actual source one-record firstReadRun.
The group copy is paid by the real preserving scan. Its first target
owner feeds columnRun while the original row remains framed. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourFirstReadTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Register := Option Bool
inductive Bank | row | group | save | rev | first (b : RecipeTourFirstTM2.Bank) | column (b : RecipeTourColumnTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stacks := Bank → List Bool
inductive Phase | copy (p : SpanWordTransformTM2.Phase) | first (p : RecipeTourFirstTM2.Phase)
  | column (p : RecipeTourColumnTM2.Phase) | done (b : Bool) | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def copySlot : SpanWordTransformTM2.Bank → Bank
  | .src => .group | .save => .save | .rev => .rev | .out => .first .group
def columnSlot : RecipeTourColumnTM2.Bank → Bank
  | .group => .group | .candidate => .first .out | b => .column b
def copyLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> simp_all [copySlot]⟩,fun _ => Equiv.refl Bool⟩
def firstLayout : Layout RecipeTourFirstTM2.Alphabet Alphabet :=
  ⟨⟨Bank.first,fun _ _ h => Bank.first.inj h⟩,fun _ => Equiv.refl Bool⟩
def columnLayout : Layout RecipeTourColumnTM2.Alphabet Alphabet :=
  ⟨⟨columnSlot,by intro a b h;cases a <;> cases b <;> simp_all [columnSlot]⟩,fun _ => Equiv.refl Bool⟩
def next : Register → Phase | some b => .done b | none => .invalid
def machine : Phase → Stmt
  | .copy p => relocate copyLayout Phase.copy (fun _ => .first (.literal (.take (.literal 1)))) (SpanWordTransformTM2.machine p)
  | .first p => relocate firstLayout Phase.first (fun _ => .column (.compare (.packet (.left,false)))) (RecipeTourFirstTM2.machine p)
  | .column p => relocate columnLayout Phase.column next (RecipeTourColumnTM2.machine p)
  | .done b => .load (fun _ => some b) .halt
  | .invalid => .halt
def owned (u g : List Bool) (f : RecipeTourFirstTM2.Stacks) : Stacks
  | .row => u | .group => g | .first b => f b | _ => []
def start (u g : List Bool) (v : Register) : Cfg :=
  ⟨some (.copy (.take (.mask true))),v,owned u g (RecipeTourFirstTM2.owned [] [] [] [] [])⟩
def colBank (b : Bool) : Bank := columnSlot (RecipeTourColumnTM2.outputBank b)
theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | copy p => rw [machine,relocate_calls]; exact SpanWordTransformTM2.stack_calls p
  | first p => rw [machine,relocate_calls]; exact RecipeTourFirstTM2.stack_calls p
  | column p => rw [machine,relocate_calls]; exact RecipeTourColumnTM2.stack_calls p
  | _ => exact Nat.zero_le _

private theorem view {K : Type} (e : Layout (fun _ : K => Bool) Alphabet)
    (he : ∀ k,e.symbols k=Equiv.refl Bool) (s : Stacks) (k : K) :
    project e s k=s (e.slot k) := by simp [project,he]

private theorem framing {K : Type} (e : Layout (fun _ : K => Bool) Alphabet)
    (he : ∀ k,e.symbols k=Equiv.refl Bool) {s t : Stacks} {d : K → List Bool}
    (hp : project e s=d) (hv : ∀ k,d k=t (e.slot k))
    (hf : ∀ j,(∀ k,j≠e.slot k)→s j=t j) : s=t := by
  funext j
  by_cases h : ∃ k,j=e.slot k
  · obtain ⟨k,rfl⟩ := h
    have h' := congrFun hp k
    rw [view e he] at h'
    exact h'.trans (hv k)
  · exact hf j (fun k e => h ⟨k,e⟩)

theorem encoded_firstRead {w u g : ℕ} (hg : g<2^w) (hw : 3<2^w) (v : Register) :
    ∃ k≤RecipeTourFirstReadMachine.price w+5, ∃ b s,
      Ticks (TM2.step machine) k (start (bits w u) (bits w g) v) ⟨some (.done b),some b,s⟩ ∧
      s .row=bits w u ∧ s (colBank b)=bits w (columnRun w g (firstRun w g).1).1 := by
  let U := bits w u
  let G := bits w g
  let T := bits w (firstRun w g).1
  have h1 : 1<2^w := by omega
  have ha : (firstRun w g).1+1<2^w := by
    rw [firstRun_spec hg h1]; unfold Patience.Tour.firstTarget
    change (if g=1 then 2 else 1)+1<2^w
    split <;> omega
  obtain ⟨k,hk,z,t⟩ := SpanWordTransformTM2.encoded_transform (.mask true) G v
  rw [SpanWordTransformMachine.word_mask_true] at t
  obtain ⟨s,e,hp,hf⟩ := halt_to_next copyLayout Phase.copy (fun _ => .first (.literal (.take (.literal 1))))
    SpanWordTransformTM2.machine machine (fun _ => rfl) t (b := start U G v) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  let s1 := owned U G (RecipeTourFirstTM2.owned G [] [] [] [])
  have es : s=s1 := by
    apply framing copyLayout (fun _ => rfl) hp
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf j hj]; cases j <;> first | rfl | (rename_i j;cases j <;> first | rfl | exact False.elim (hj .out rfl))
  rw [es] at e
  obtain ⟨l,hl,z',t'⟩ := RecipeTourFirstTM2.encoded_first hg h1 z
  let s2 := owned U G (RecipeTourFirstTM2.owned G (bits w 1) (bits w (conditional w g 1).1.1) (bits w (conditional w 1 g).1.1) T)
  obtain ⟨s',e',hp',hf'⟩ := halt_to_next firstLayout Phase.first (fun _ => .column (.compare (.packet (.left,false))))
    RecipeTourFirstTM2.machine machine (fun _ => rfl) t' (b := ⟨some (.first (.literal (.take (.literal 1)))),z,s1⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  have es' : s'=s2 := by
    apply framing firstLayout (fun _ => rfl) hp'
    · intro j; cases j <;> rfl
    · intro j hj; rw [hf' j hj]; cases j <;> first | rfl | exact False.elim (hj _ rfl)
  rw [es'] at e'
  obtain ⟨m,hm,b,c,t'' ,hc⟩ := RecipeTourColumnTM2.encoded_column hg ha z'
  obtain ⟨s'',e'',hp'',hf''⟩ := halt_to_next columnLayout Phase.column next
    RecipeTourColumnTM2.machine machine (fun _ => rfl) t''
    (b := ⟨some (.column (.compare (.packet (.left,false)))),z',s2⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext j; rw [view _ (fun _ => rfl)]; cases j <;> rfl)
  have hr : s'' .row=U := hf'' .row (by intro j;cases j <;> decide)
  have hcol : s'' (colBank b)=bits w (columnRun w g (firstRun w g).1).1 := by
    have h := congrFun hp'' (RecipeTourColumnTM2.outputBank b)
    rw [view _ (fun _ => rfl)] at h
    exact h.trans hc
  simp [G,bits_length,SpanWordTransformMachine.price] at hk
  exact ⟨k+l+m,by unfold RecipeTourFirstReadMachine.price RecipeTourFirstMachine.price RecipeTourColumnMachine.price at *;omega,b,s'',
    ticks_join (ticks_join e e') e'',hr,hcol⟩

end Patience.Orders.Query.RecipeTourFirstReadTM2
