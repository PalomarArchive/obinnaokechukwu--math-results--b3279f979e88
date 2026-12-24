module
public import Patience.OrdersRecipePreparedQueryLoadMachine
public import Patience.OrdersRecipePhysicalResizeTM2
public import Patience.OrdersStackLinker

/-! # Actual prepared query load: both record words resized to the shared
restored factor-width template; the actual factor stream remains framed. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePreparedQueryLoadTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Symbol := TensorStreamMachine.Symbol
abbrev Register := RecipePhysicalResizeTM2.Register
inductive Bank | template | rawRow | rawCol | row | col | saved | rev | stream
deriving DecidableEq, Repr, Fintype
def Alphabet : Bank → Type | .stream => Symbol | _ => Bool
inductive Phase | resize (row : Bool) (p : RecipePhysicalResizeTM2.Phase) | done
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def slot (b : Bool) : RecipePhysicalResizeTM2.Bank → Bank
  | .target => .template | .saved => .saved | .rev => .rev
  | .source => if b then .rawRow else .rawCol
  | .output => if b then .row else .col
def layout (b : Bool) : Layout RecipePhysicalResizeTM2.Alphabet Alphabet :=
  ⟨⟨slot b,by intro a c h;cases b <;> cases a <;> cases c <;> simp_all [slot]⟩,
    fun k => by cases b <;> cases k <;> exact Equiv.refl Bool⟩
def next : Bool → Phase | true => .resize false .target | false => .done
def machine : Phase → Stmt
  | .resize b p => relocate (layout b) (Phase.resize b) (fun _ => next b) (RecipePhysicalResizeTM2.machine p)
  | .done => .halt

def owned (z i j r c : List Bool) (t : List Symbol) : (k : Bank) → List (Alphabet k)
  | .template => z | .rawRow => i | .rawCol => j | .row => r | .col => c | .saved | .rev => []
  | .stream => t
def start (t : List Symbol) (z i j : List Bool) (v : Register) : Cfg :=
  ⟨some (.resize true .target),v,owned z i j [] [] t⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | resize b p => rw [machine,relocate_calls]; exact RecipePhysicalResizeTM2.stack_calls p
  | done => exact Nat.zero_le _

theorem encoded_load {u w i j : ℕ} (t : List Symbol) (z : List Bool) (hz : z.length=w)
    (hi : i<2^u) (hj : j<2^u) (v : Register) :
    ∃ k≤RecipePreparedQueryLoadMachine.price u w+1, ∃ v',
      Ticks (TM2.step machine) k (start t z (bits u i) (bits u j) v)
        ⟨none,v',owned z [] [] (bits w i) (bits w j) t⟩ := by
  let I := bits u i
  let J := bits u j
  let R := bits w i
  let C := bits w j
  obtain ⟨k,hk,v1,h⟩ := RecipePhysicalResizeTM2.encoded_resize z hz hi v
  obtain ⟨s,hs,hp,hf⟩ := halt_to_next (layout true) (Phase.resize true) (fun _ => next true)
    RecipePhysicalResizeTM2.machine machine (fun _ => rfl) h
    (b := start t z I J v) (by
      refine ⟨rfl,rfl,?_⟩; funext k; cases k <;> simp [project,layout,slot,start,owned,
        RecipePhysicalResizeTM2.active,RecipePhysicalResizeTM2.bank,RecipePhysicalResize.start,I]
      all_goals change List.map id _ = _; rw [List.map_id_fun]; rfl)
  have es : s=owned z [] J R [] t := by
    funext b
    cases b
    · have e := congrFun hp .target; change List.map id (s .template)=z at e; rwa [List.map_id_fun] at e
    · have e := congrFun hp .source; change List.map id (s .rawRow)=[] at e; rwa [List.map_id_fun] at e
    · exact hf .rawCol (by intro k; cases k <;> decide)
    · have e := congrFun hp .output; change List.map id (s .row)=R at e; rwa [List.map_id_fun] at e
    · exact hf .col (by intro k; cases k <;> decide)
    · have e := congrFun hp .saved; change List.map id (s .saved)=[] at e; rwa [List.map_id_fun] at e
    · have e := congrFun hp .rev; change List.map id (s .rev)=[] at e; rwa [List.map_id_fun] at e
    · exact hf .stream (by intro k; cases k <;> decide)
  rw [es] at hs
  obtain ⟨l,hl,v2,h'⟩ := RecipePhysicalResizeTM2.encoded_resize z hz hj v1
  obtain ⟨s',hs',hp',hf'⟩ := halt_to_next (layout false) (Phase.resize false) (fun _ => next false)
    RecipePhysicalResizeTM2.machine machine (fun _ => rfl) h'
    (b := ⟨some (next true),v1,owned z [] J R [] t⟩) (by
      refine ⟨rfl,rfl,?_⟩; funext k; cases k <;> simp [project,layout,slot,owned,
        RecipePhysicalResizeTM2.active,RecipePhysicalResizeTM2.bank,RecipePhysicalResize.start,J]
      all_goals change List.map id _ = _; rw [List.map_id_fun]; rfl)
  have es' : s'=owned z [] [] R C t := by
    funext b
    cases b
    · have e := congrFun hp' .target; change List.map id (s' .template)=z at e; rwa [List.map_id_fun] at e
    · exact hf' .rawRow (by intro k; cases k <;> decide)
    · have e := congrFun hp' .source; change List.map id (s' .rawCol)=[] at e; rwa [List.map_id_fun] at e
    · exact hf' .row (by intro k; cases k <;> decide)
    · have e := congrFun hp' .output; change List.map id (s' .col)=C at e; rwa [List.map_id_fun] at e
    · have e := congrFun hp' .saved; change List.map id (s' .saved)=[] at e; rwa [List.map_id_fun] at e
    · have e := congrFun hp' .rev; change List.map id (s' .rev)=[] at e; rwa [List.map_id_fun] at e
    · exact hf' .stream (by intro k; cases k <;> decide)
  rw [es'] at hs'
  exact ⟨k+l+1,by unfold RecipePreparedQueryLoadMachine.price;omega,v2,ticks_join (ticks_join hs hs') (ticks_one rfl)⟩

noncomputable section
local instance : Fintype RecipePhysicalResizeTM2.Phase := Fintype.ofFinite _
deriving instance Fintype for Phase
end

end Patience.Orders.Query.RecipePreparedQueryLoadTM2
