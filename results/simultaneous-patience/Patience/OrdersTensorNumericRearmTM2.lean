module
public import Patience.OrdersRadixFactorHeadInputsTM2
public import Patience.OrdersRecipeGridTransferTM2
public import Patience.OrdersTensorNumericRearm

/-! Actual standard lowering of the source tail route. The old raw word
is physically discarded, the normalized remainder is reversed into
scratch and restored into the actual raw input owner. -/
@[expose] public section
namespace Patience.Orders.Query.TensorTailRouteTM2
open Turing Patience.Orders.Binary ConditionalTM2 CountedStackCompiler
abbrev Source := TensorTailRouteMachine.Config
abbrev Phase := TensorTailRouteMachine.Phase
abbrev Register := Option Bool
inductive Bank | raw | rem | work deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
def jump (p : Phase) : Stmt := .goto (fun _=>p)
def machine : Phase → Stmt
  | .clear => .pop .raw (fun _ x=>x) (.goto (fun | none=>.take | some _=>.clear))
  | .take => .pop .rem (fun _ x=>x) (.goto (fun | none=>.restore | some x=>.save x))
  | .save x => .push .work (fun _=>x) (jump .take)
  | .restore => .pop .work (fun _ x=>x) (.goto (fun | none=>.done | some x=>.put x))
  | .put x => .push .raw (fun _=>x) (jump .restore)
  | .done => .halt
def bank (c : Source) : Bank→List Bool | .raw=>c.raw | .rem=>c.rem | .work=>c.work
def active (c : Source) (v : Register) : Cfg := ⟨some c.pc,v,bank c⟩
def halted (c : Source) (v : Register) : Cfg := ⟨none,v,bank c⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
theorem step_refines (c : Source) (v : Register) (h : c.pc≠.done) :
    ∃ z, TM2.step machine (active c v)=some (active (TensorTailRouteMachine.step c) z) := by
  rcases c with ⟨pc,x,y,w⟩
  cases pc with
  | clear =>
    refine ⟨x.head?,?_⟩
    cases x <;> simp only [active,TM2.step,machine,TM2.stepAux,TensorTailRouteMachine.step,Option.some.injEq]
    all_goals congr 1; funext b; cases b <;> rfl
  | take =>
    refine ⟨y.head?,?_⟩
    cases y <;> simp only [active,TM2.step,machine,TM2.stepAux,TensorTailRouteMachine.step,Option.some.injEq]
    all_goals congr 1; funext b; cases b <;> rfl
  | save x =>
    refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TensorTailRouteMachine.step,Option.some.injEq]
    congr 1; funext b; cases b <;> rfl
  | restore =>
    refine ⟨w.head?,?_⟩
    cases w <;> simp only [active,TM2.step,machine,TM2.stepAux,TensorTailRouteMachine.step,Option.some.injEq]
    all_goals congr 1; funext b; cases b <;> rfl
  | put x =>
    refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TensorTailRouteMachine.step,Option.some.injEq]
    congr 1; funext b; cases b <;> rfl
  | done => exact False.elim (h rfl)

theorem source_still (c : Source) (h : c.pc=.done) (n : ℕ) : TensorTailRouteMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [TensorTailRouteMachine.run,TensorTailRouteMachine.step,h] using ih

theorem exact_execution (n : ℕ) (c : Source) (v : Register)
    (h : (TensorTailRouteMachine.run n c).pc=.done) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v)
      (halted (TensorTailRouteMachine.run n c) z) := by
  induction n generalizing c v with
  | zero =>
    change c.pc=.done at h
    exact ⟨1,le_rfl,v,ticks_one (by simp [active,halted,TM2.step,machine,h,TensorTailRouteMachine.run])⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · refine ⟨1,by omega,v,?_⟩
      rw [source_still c hc]
      exact ticks_one (by simp [active,halted,TM2.step,machine,hc])
    · obtain ⟨z,hz⟩ := step_refines c v hc
      obtain ⟨k,hk,u,ht⟩ := ih (TensorTailRouteMachine.step c) z h
      exact ⟨k+1,by omega,u,.cons hz ht⟩

theorem encoded_route (raw rem : List Bool) (v : Register) :
    ∃ k≤raw.length+4*rem.length+4, ∃ z,
      Ticks (TM2.step machine) k (active ⟨.clear,raw,rem,[]⟩ v)
        (halted ⟨.done,rem,[],[]⟩ z) := by
  have h := TensorTailRouteMachine.route_input raw rem
  obtain ⟨k,hk,z,ht⟩ := exact_execution (TensorTailRouteMachine.price raw rem) ⟨.clear,raw,rem,[]⟩ v (by rw [h])
  rw [h] at ht
  exact ⟨k,by simpa [TensorTailRouteMachine.price] using hk,z,ht⟩

end Patience.Orders.Query.TensorTailRouteTM2

/-! Numeric rearm on the literal radix-head bank set. Both wide
remainder owners are trimmed in place, the restored divisor is popped,
and the normalized remainders are physically routed back to the fixed
raw banks. No live factor payload is assumed copied or discarded. -/
namespace Patience.Orders.Query.TensorNumericRearmTM2
open Turing Function Patience.Orders.Binary
open StackLinker ConditionalTM2 CountedStackCompiler
abbrev Bank := RadixFactorHeadInputsTM2.Bank
abbrev Alphabet := RadixFactorHeadInputsTM2.Alphabet
abbrev Register := RadixFactorHeadInputsTM2.Register
abbrev Stacks := RadixFactorHeadInputsTM2.Stacks
inductive Phase | trim (left : Bool) (p : RecipeGridTransferTM2.Phase) | drainDivisor
  | route (left : Bool) (p : TensorTailRouteTM2.Phase) | done
noncomputable section
local instance : Fintype TensorTailRouteMachine.Phase := Fintype.ofFinite _
local instance : Fintype TensorRemainderMachine.Phase := Fintype.ofFinite _
deriving instance Fintype for Phase
end
instance : Inhabited Phase := ⟨.trim true (.read,false)⟩
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def trimSlot (l : Bool) : RecipeGridTransferTM2.Bank → Bank
  | .original => .div l .remainder
  | .temp => .work
def trimLayout (l : Bool) : Layout RecipeGridTransferTM2.Alphabet Alphabet :=
  ⟨⟨trimSlot l,by intro a b h; cases a <;> cases b <;> simp_all [trimSlot]⟩,fun _=>Equiv.refl Bool⟩
def routeSlot (l : Bool) : TensorTailRouteTM2.Bank → Bank
  | .raw => .raw l | .rem => .div l .remainder | .work => .work
def routeLayout (l : Bool) : Layout TensorTailRouteTM2.Alphabet Alphabet :=
  ⟨⟨routeSlot l,by intro a b h; cases a <;> cases b <;> simp_all [routeSlot]⟩,fun _=>Equiv.refl Bool⟩
def trimEntry (l : Bool) : Phase := .trim l (.read,false)
def afterTrim (l : Bool) : Phase := if l then trimEntry false else .drainDivisor
def afterRoute (l : Bool) : Phase := if l then .route false .clear else .done
def machine : Phase → Stmt
  | .trim l p => relocate (trimLayout l) (Phase.trim l) (fun _=>afterTrim l) (RecipeGridTransferTM2.machine p)
  | .drainDivisor => .pop .divisor (fun _ x=>x) (.goto (fun | none=>.route true .clear | some _=>.drainDivisor))
  | .route l p => relocate (routeLayout l) (Phase.route l) (fun _=>afterRoute l) (TensorTailRouteTM2.machine p)
  | .done => .halt
theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | trim l p => rw [machine,relocate_calls]; exact RecipeGridTransferTM2.stack_calls p
  | route l p => rw [machine,relocate_calls]; exact TensorTailRouteTM2.stack_calls p
  | drainDivisor => exact le_rfl
  | done => exact Nat.zero_le _

def data (x y d a b : List Bool) : Stacks
  | .raw true => x | .raw false => y
  | .div true .remainder => a | .div false .remainder => b
  | .divisor => d
  | _ => []
def terminal (r : List Bool) : DivisionMachine.Config :=
  ⟨.done,[],[],[],r,[],[],DivisionMachine.cleanInner⟩
theorem data_actual (x y d a b : List Bool) :
    data x y d a b=RadixFactorHeadInputsTM2.owned x y d (terminal a) (terminal b) [] [] [] := by
  funext k
  cases k with
  | raw l => cases l <;> rfl
  | div l k => cases l <;> cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  | divisor | work => rfl
  | payload b => cases b <;> rfl
theorem data_rearmed (x y : List Bool) :
    data x y [] [] []=(RadixFactorHeadInputsTM2.start x y [] none).stk := by
  funext k
  cases k with
  | raw l => cases l <;> rfl
  | div l k => cases l <;> cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  | divisor | work => rfl
  | payload b => cases b <;> rfl

private theorem linked_exact {B L : Type} [DecidableEq B] {Γ : B → Type}
    (e : Layout Γ Alphabet) (tag : L → Phase) (finish : Register → Phase)
    (child : L → TM2.Stmt Γ L Register)
    (hCode : ∀ p,machine (tag p)=relocate e tag finish (child p))
    {p : L} {v z : Register} {s t : Stacks} {n : ℕ}
    (h : Ticks (TM2.step child) n ⟨some p,v,project e s⟩ ⟨none,z,project e t⟩)
    (hF : ∀ j,(∀ k,j≠e.slot k)→t j=s j) :
    Ticks (TM2.step machine) n ⟨some (tag p),v,s⟩ ⟨some (finish z),z,t⟩ := by
  obtain ⟨u,hU,hP,hFrame⟩ := halt_to_next e tag finish child machine hCode h
    (b:=⟨some (tag p),v,s⟩) ⟨rfl,rfl,rfl⟩
  have hu : u=t := by
    funext j
    by_cases hm : ∃ k,j=e.slot k
    · obtain ⟨k,rfl⟩ := hm
      exact (List.map_injective_iff.mpr (e.symbols k).symm.injective) (congrFun hP k)
    · have hn : ∀ k,j≠e.slot k := fun k he=>hm ⟨k,he⟩
      exact (hFrame _ hn).trans (hF _ hn).symm
  rwa [hu] at hU

theorem trim_round {w i : ℕ} (hi : i<2^w) (l : Bool) (x y d other : List Bool) (v : Register) :
    let s := data x y d (if l then bits (w+1) i else other) (if l then other else bits (w+1) i)
    let t := data x y d (if l then bits w i else other) (if l then other else bits w i)
    Ticks (TM2.step machine) (4*w+6) ⟨some (trimEntry l),v,s⟩
      ⟨some (afterTrim l),none,t⟩ := by
  dsimp only
  let s := data x y d (if l then bits (w+1) i else other) (if l then other else bits (w+1) i)
  let t := data x y d (if l then bits w i else other) (if l then other else bits w i)
  have h := RecipeGridTransferTM2.encoded_trim hi v
  have hs : project (trimLayout l) s=RecipeGridTransferTM2.owned (bits (w+1) i) [] := by
    funext b; cases l <;> cases b <;> first | rfl | (change List.map id _=_; rw [List.map_id_fun]; rfl)
  have ht : project (trimLayout l) t=RecipeGridTransferTM2.owned (bits w i) [] := by
    funext b; cases l <;> cases b <;> first | rfl | (change List.map id _=_; rw [List.map_id_fun]; rfl)
  apply linked_exact (trimLayout l) (Phase.trim l) (fun _=>afterTrim l) RecipeGridTransferTM2.machine (fun _=>rfl)
  · rw [hs,ht]
    exact h
  · intro j hj
    cases l <;> cases j <;> first | rfl | (rename_i b; cases b <;> rfl) | (rename_i b k; cases b <;> cases k <;> first | rfl | exact False.elim (hj .original rfl))

theorem drain_divisor (x y d a b : List Bool) (v : Register) :
    Ticks (TM2.step machine) (d.length+1) ⟨some .drainDivisor,v,data x y d a b⟩
      ⟨some (.route true .clear),none,data x y [] a b⟩ := by
  induction d generalizing v with
  | nil =>
    apply ticks_one
    simp only [TM2.step,machine,TM2.stepAux,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  | cons z d ih =>
    have h : TM2.step machine ⟨some .drainDivisor,v,data x y (z::d) a b⟩ =
        some ⟨some .drainDivisor,some z,data x y d a b⟩ := by
      simp only [TM2.step,machine,TM2.stepAux,Option.some.injEq]
      congr 1; funext k; cases k <;> first | rfl | (rename_i b; cases b <;> rfl) | (rename_i b k; cases b <;> cases k <;> rfl)
    exact .cons h (ih (some z))

theorem route_round (l : Bool) (raw rem otherRaw otherRem d : List Bool) (v : Register) :
    let s := data (if l then raw else otherRaw) (if l then otherRaw else raw) d
      (if l then rem else otherRem) (if l then otherRem else rem)
    let t := data (if l then rem else otherRaw) (if l then otherRaw else rem) d
      (if l then [] else otherRem) (if l then otherRem else [])
    ∃ k≤raw.length+4*rem.length+4, ∃ z,
      Ticks (TM2.step machine) k ⟨some (.route l .clear),v,s⟩ ⟨some (afterRoute l),z,t⟩ := by
  dsimp only
  let s := data (if l then raw else otherRaw) (if l then otherRaw else raw) d
      (if l then rem else otherRem) (if l then otherRem else rem)
  let t := data (if l then rem else otherRaw) (if l then otherRaw else rem) d
      (if l then [] else otherRem) (if l then otherRem else [])
  obtain ⟨k,hk,z,h⟩ := TensorTailRouteTM2.encoded_route raw rem v
  have hs : project (routeLayout l) s=TensorTailRouteTM2.bank ⟨.clear,raw,rem,[]⟩ := by
    funext b; cases l <;> cases b <;> first | rfl | (change List.map id _=_; rw [List.map_id_fun]; rfl)
  have ht : project (routeLayout l) t=TensorTailRouteTM2.bank ⟨.done,rem,[],[]⟩ := by
    funext b; cases l <;> cases b <;> first | rfl | (change List.map id _=_; rw [List.map_id_fun]; rfl)
  refine ⟨k,hk,z,?_⟩
  apply linked_exact (routeLayout l) (Phase.route l) (fun _=>afterRoute l) TensorTailRouteTM2.machine (fun _=>rfl)
  · rw [hs,ht]
    exact h
  · intro j hj
    cases l <;> cases j <;> first | rfl | (rename_i b; cases b <;> first | rfl | exact False.elim (hj .raw rfl)) |
      (rename_i l b; cases l <;> cases b <;> first | rfl | exact False.elim (hj .rem rfl))

def price (w : ℕ) := 17*w+22

/-- The exact rearm from the physical wide-divider leftover state after
factor payloads are consumed. No quotient value is assumed and every
retired numeric stack is empty at the actual endpoint. -/
theorem encoded_rearm {w i j d : ℕ} (hi:i<2^w) (hj:j<2^w) (v : Register) :
    ∃ k≤price w, ∃ z : Register,
      Ticks (TM2.step machine) k
        ⟨some (trimEntry true),v,RadixFactorHeadInputsTM2.owned [] [] (bits (w+1) d)
          (terminal (bits (w+1) i)) (terminal (bits (w+1) j)) [] [] []⟩
        ⟨some .done,z,(RadixFactorHeadInputsTM2.start (bits w i) (bits w j) [] none).stk⟩ := by
  have h1 := trim_round hi true [] [] (bits (w+1) d) (bits (w+1) j) v
  have h2 := trim_round hj false [] [] (bits (w+1) d) (bits w i) none
  have h3 := drain_divisor [] [] (bits (w+1) d) (bits w i) (bits w j) none
  obtain ⟨k,hk,z,h4⟩ := route_round true [] (bits w i) [] (bits w j) [] none
  obtain ⟨l,hl,u,h5⟩ := route_round false [] (bits w j) (bits w i) [] [] z
  rw [bits_length] at hk hl h3
  refine ⟨(4*w+6)+(4*w+6)+(w+1+1)+k+l,?_,u,?_⟩
  · unfold price; simp only [List.length_nil,Nat.zero_add] at hk hl; omega
  · rw [←data_actual,←data_rearmed]
    exact ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5

end Patience.Orders.Query.TensorNumericRearmTM2
