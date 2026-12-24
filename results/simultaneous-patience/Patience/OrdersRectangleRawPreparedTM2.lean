module
public import Patience.OrdersRectangleRawCapTM2
public import Patience.OrdersChosenPreparedOneTape
public import Patience.OrdersCostRectangleBound

/-! # Actual raw large-rectangle cap to selected order and prepared factors

The exact physical cap owned by the raw rectangle is the prepared
machine's input bank, with no copy or reconstruction. No existing
stock prefix is rerun. All six original raw owners are untouched
by the selected-order and prepared-stream computation. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleRawPreparedTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Raw := RectangleRawCapTM2.Bank
abbrev Prep := ChosenPreparedStreamTM2.Bank
inductive Bank | raw (k : Raw) | prep (k : Prep)
deriving DecidableEq
abbrev Alphabet : Bank → Type
  | .raw k => RectangleRawCapTM2.Alphabet k
  | .prep k => ChosenPreparedStreamTM2.Alphabet k
abbrev Register := ChosenPreparedStreamTM2.Register
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
inductive Phase
  | raw (q : RectangleRawCapTM2.Phase)
  | prepare (selected : Bool) (q : ChosenPreparedStreamTM2.Phase)
  | done (selected : Bool) | bad
instance : Inhabited Phase := ⟨.raw default⟩
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def rawLayout : Layout RectangleRawCapTM2.Alphabet Alphabet :=
  ⟨⟨Bank.raw,fun _ _ h => Bank.raw.inj h⟩,fun _ => Equiv.refl _⟩
abbrev capBank : Bank := .raw (.cap (.post .out))
def prepSlot (k : Prep) : Bank :=
  if k=ChosenPreparedStreamTM2.inputKey then capBank else .prep k
def prepLayout : Layout ChosenPreparedStreamTM2.Alphabet Alphabet :=
  ⟨⟨prepSlot,by
      intro k l h
      unfold prepSlot at h
      by_cases hk : k=ChosenPreparedStreamTM2.inputKey <;>
        by_cases hl : l=ChosenPreparedStreamTM2.inputKey <;> simp_all⟩,
    fun j => by
      change ChosenPreparedStreamTM2.Alphabet j ≃ Alphabet (prepSlot j)
      unfold prepSlot
      split
      · rename_i h;subst j;exact Equiv.refl Bool
      · exact Equiv.refl _⟩

def machine (A : ℕ) : Phase → Stmt
  | .raw (.cap b (.done _)) => .load (fun _ => none) (.goto (fun _ => .prepare b default))
  | .raw p => relocate rawLayout Phase.raw (fun _ => .bad) (RectangleRawCapTM2.machine p)
  | .prepare b p => relocate prepLayout (Phase.prepare b) (fun _ => .done b) (ChosenPreparedStreamTM2.machine A p)
  | .done _ | .bad => .halt

def lifted (s : RectangleRawCapTM2.Stacks) : Stacks
  | .raw k => s k
  | .prep _ => []

def input (w m n rank q i j : ℕ) (v : Register) : Cfg :=
  ⟨some (.raw (.raw (.front (.choose,.left false)))),v,
    lifted (RectangleRawCapTM2.input w m n rank q i j v).stk⟩

def price (A w : ℕ) := RectangleRawCapTM2.price w+1+ChosenPreparedStreamTM2.timeBound A (w+8)

theorem stack_calls (A : ℕ) (p : Phase) : stackCalls (machine A p)≤max (A+1) 14 := by
  cases p with
  | raw p =>
    cases p with
    | cap b p =>
      cases p <;> first | exact Nat.zero_le _ |
        (simp only [machine,relocate_calls]; exact (RectangleRawCapTM2.stack_calls _).trans (by omega))
    | _ => simp only [machine,relocate_calls]; exact (RectangleRawCapTM2.stack_calls _).trans (by omega)
  | prepare b p => rw [machine,relocate_calls];exact ChosenPreparedStreamTM2.stack_calls A p
  | done | bad => exact Nat.zero_le _

private theorem raw_code (A : ℕ) (p : RectangleRawCapTM2.Phase) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (RectangleRawCapTM2.machine p) v (project rawLayout s)).l.isSome) :
    machine A (.raw p)=relocate rawLayout Phase.raw (fun _ => .bad) (RectangleRawCapTM2.machine p) := by
  cases p with
  | cap b p => cases p <;> first | rfl | cases h
  | _ => rfl

private theorem rawView (s : Stacks) (k : Raw) : project rawLayout s k=s (.raw k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

theorem cap_positive {T : ℕ} (h : 23≤T) : 0<Query.cap T :=
  (le_cap_iff (by omega)).2 (by change 5≤T;omega)

theorem encoded_large_prepared {A w m n rank i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1)
    (q : ℕ) (v : Register) :
    let T := min m n-rank+1
    let R := Query.cap T
    let W := W (lastLevel A R+1) R
    let r := width (recipe A R)
    let b := decide (n≤m)
    let raw := RectangleRawSimpleTM2.rawOwned w m n rank q i j
      (RectangleRawSimpleTM2.spanValues w (min m n) rank) []
    ∃ k≤price A w, ∃ z s, Ticks (TM2.step (machine A)) k (input w m n rank q i j v)
      ⟨some (.done b),z,s⟩ ∧
      ChosenPreparedStreamTM2.result (project prepLayout s)=bits (inputLength r) r ∧
      ChosenPreparedStreamTM2.prepared (project prepLayout s)=TensorStreamMachine.prepared W (recipe A R) ∧
      (ChosenPreparedStreamTM2.prepared (project prepLayout s)).length≤ChosenPreparedStreamTM2.sizeBound A (w+8) ∧
      ChosenPreparedStreamTM2.accumulator (project prepLayout s)=bits (W+1) r ∧
      ChosenPreparedStreamTM2.template (project prepLayout s)=List.replicate W false ∧
      ChosenPreparedStreamTM2.wideTemplate (project prepLayout s)=List.replicate (W+1) false ∧
      (∀ u : RectangleRawSimpleTM2.Bank, RectangleRawCapTM2.Bank.raw u≠RectangleRawCapTM2.spanBank →
        s (.raw (.raw u))=raw u) := by
  intro T R W r b raw
  obtain ⟨l,hl,g,z,f,F,hCap,hKeep⟩ := RectangleRawCapTM2.physical_large_cap hm hn hk hi hj hL q v
  have R0 : Related rawLayout Phase.raw (fun _ => .bad)
      (RectangleRawCapTM2.input w m n rank q i j v) (input w m n rank q i j v) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [rawView];rfl
  obtain ⟨s,S,SP,SF⟩ := StackActiveRelocate.active_to_next rawLayout Phase.raw (fun _ => .bad)
    RectangleRawCapTM2.machine (machine A) (raw_code A) F R0
  have sf (k : Raw) : s (.raw k)=f k := by
    have e := congrFun SP k
    rwa [rawView] at e
  have hcap : s capBank=bits (w+8) R := (sf _).trans hCap
  have hRawN : ∀ u : RectangleRawSimpleTM2.Bank, RectangleRawCapTM2.Bank.raw u≠RectangleRawCapTM2.spanBank →
      s (.raw (.raw u))=raw u := fun u h => (sf _).trans (hKeep u h)
  have fresh (k : Prep) : s (.prep k)=[] := SF _ (by intro k h;cases h)
  have pos : 0<R := cap_positive hL
  have hN : min m n<2^w := (min_le_left ..).trans_lt hm
  have hT : T≤2^w := by unfold T;omega
  have hp : 0<2^w := by positivity
  have hRf : R<2^(w+8) := by
    have h := (cap_le_size T).trans hT
    rw [show 2^(w+8)=2^w*256 by rw [pow_add];rfl]
    omega
  obtain ⟨k,hk,z',g',K,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ChosenPreparedStreamTM2.encoded_prepared (A := A) pos hRf
  have hSwitch : Ticks (TM2.step (machine A)) 1 ⟨some (.raw (.cap b (.done g))),z,s⟩
      ⟨some (.prepare b default),none,s⟩ := ticks_one rfl
  have R1 : Related prepLayout (Phase.prepare b) (fun _ => .done b)
      (ChosenPreparedStreamTM2.input (bits (w+8) R)) (⟨some (.prepare b default),none,s⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    by_cases h : k=ChosenPreparedStreamTM2.inputKey
    · subst k
      change List.map id (s capBank)=_
      rw [List.map_id,hcap]
      change bits (w+8) R=
        Function.update (β := fun b => List (ChosenPreparedStreamTM2.Alphabet b))
          (fun _ => []) ChosenPreparedStreamTM2.inputKey (bits (w+8) R) ChosenPreparedStreamTM2.inputKey
      rw [Function.update_self]
    · have hs : prepLayout.slot k=.prep k := by
        change prepSlot k=.prep k
        rw [prepSlot,ite_eq_right h]
      change List.map _ (s (prepLayout.slot k))=_
      have he : s (prepLayout.slot k)=[] := hs ▸ fresh k
      rw [he]
      change [] = Function.update (β := fun b => List (ChosenPreparedStreamTM2.Alphabet b))
        (fun _ => []) ChosenPreparedStreamTM2.inputKey (bits (w+8) R) k
      rw [Function.update_of_ne h]
  obtain ⟨u,U,UP,UF⟩ := halt_to_next prepLayout (Phase.prepare b) (fun _ => .done b)
    (ChosenPreparedStreamTM2.machine A) (machine A) (fun _ => rfl) K R1
  refine ⟨l+1+k,by unfold price;omega,z',u,ticks_join (ticks_join S hSwitch) U,?_,?_,?_,?_,?_,?_,?_⟩
  · rwa [UP]
  · rwa [UP]
  · rwa [UP]
  · rwa [UP]
  · rwa [UP]
  · rwa [UP]
  · intro j hj
    exact (UF _ (by intro x e;by_cases h : x=ChosenPreparedStreamTM2.inputKey <;>
      simp [prepLayout,prepSlot,h,capBank] at e)).trans (hRawN j hj)

end Patience.Orders.Query.RectangleRawPreparedTM2
