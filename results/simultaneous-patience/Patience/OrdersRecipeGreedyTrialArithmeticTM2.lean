module
public import Patience.OrdersRecipeGreedyProductTM2
public import Patience.OrdersRecipeCompareDrainTM2

/-! # Literal source greedy trial on prepared physical operands

First compute prefix times exchange, then multiply that result by
the reserve. Run the actual draining comparison against the cap,
then retire the exchange and first product. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGreedyTrialArithmeticTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Prod := RecipeGreedyProductTM2.Bank
abbrev Comp := RecipeStockTestTailTM2.Bank
inductive Bank | cap | prefixWord | exchange | reserve | product | total | prod (k : Prod) | comp (k : Comp)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := RecipeGreedyProductTM2.Register
abbrev Stacks := Bank → List Bool
inductive Phase
  | first (q : RecipeGreedyProductTM2.Phase)
  | second (q : RecipeGreedyProductTM2.Phase)
  | compare (q : RecipeStockTestTailTM2.Phase)
  | clearE (b : Bool) | clearP (b : Bool) | done (b : Bool)

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def firstSlot : Prod → Bank
  | .left => .prefixWord | .right => .exchange | .out => .product | k => .prod k
def secondSlot : Prod → Bank
  | .left => .product | .right => .reserve | .out => .total | k => .prod k
def compareSlot : Comp → Bank
  | .cap => .cap | .reserve => .total | k => .comp k
def firstLayout : Layout RecipeGreedyProductTM2.Alphabet Alphabet :=
  ⟨⟨firstSlot,by intro k l h;cases k <;> cases l <;> simp_all [firstSlot]⟩,fun _ => Equiv.refl Bool⟩
def secondLayout : Layout RecipeGreedyProductTM2.Alphabet Alphabet :=
  ⟨⟨secondSlot,by intro k l h;cases k <;> cases l <;> simp_all [secondSlot]⟩,fun _ => Equiv.refl Bool⟩
def compareLayout : Layout RecipeStockTestTailTM2.Alphabet Alphabet :=
  ⟨⟨compareSlot,by intro k l h;cases k <;> cases l <;> simp_all [compareSlot]⟩,fun _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .first q => relocate firstLayout Phase.first (fun _ => .second (.wire .read)) (RecipeGreedyProductTM2.machine q)
  | .second q => relocate secondLayout Phase.second (fun _ => .compare (.packet ⟨.left,false⟩))
      (RecipeGreedyProductTM2.machine q)
  | .compare q => relocate compareLayout Phase.compare (fun r => .clearE (r.getD false))
      (RecipeStockTestTailTM2.machine q)
  | .clearE b => StackBankDrain.loop .exchange (.clearE b) (.clearP b)
  | .clearP b => StackBankDrain.loop .product (.clearP b) (.done b)
  | .done b => .load (fun _ => some b) .halt

def owned (R c e z p y : List Bool) : Stacks
  | .cap => R | .prefixWord => c | .exchange => e | .reserve => z | .product => p | .total => y | _ => []
def input (R c e z : List Bool) (v : Register) : Cfg :=
  ⟨some (.first (.wire .read)),v,owned R c e z [] []⟩

theorem stack_calls (q : Phase) : stackCalls (machine q)≤1 := by
  cases q with
  | first q | second q => rw [machine,relocate_calls]; exact RecipeGreedyProductTM2.stack_calls q
  | compare q => rw [machine,relocate_calls]; exact RecipeStockTestTailTM2.stack_calls q
  | clearE | clearP => rw [machine,StackBankDrain.stack_calls]
  | done => exact Nat.zero_le _

private theorem firstView (s : Stacks) (k : Prod) : project firstLayout s k=s (firstSlot k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl
private theorem secondView (s : Stacks) (k : Prod) : project secondLayout s k=s (secondSlot k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl
private theorem compareView (s : Stacks) (k : Comp) : project compareLayout s k=s (compareSlot k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

def price (w : ℕ) := 2*RecipeGreedyProductTM2.price w+RecipeStockTestTailTM2.price w+2*(w+1)+1

theorem encoded_trial {w R c e z : ℕ} (hR : R<2^w) (hc : 0<c) (he : 0<e) (hz : 0<z)
    (h : c*e*z<2^w) (v : Register) :
    ∃ k≤price w, Ticks (TM2.step machine) k (input (bits w R) (bits w c) (bits w e) (bits w z) v)
      ⟨none,some (decide (c*e*z≤R)),owned (bits w R) (bits w c) [] (bits w z) [] []⟩ := by
  let R' := bits w R
  let C := bits w c
  let E := bits w e
  let Z := bits w z
  let P := bits w (c*e)
  let Y := bits w (c*e*z)
  let flag := decide (c*e*z≤R)
  have hp : c*e<2^w := (Nat.le_mul_of_pos_right (c*e) hz).trans_lt h
  have hc' : c<2^w := (Nat.le_mul_of_pos_right c he).trans_lt hp
  have he' : e<2^w := (Nat.le_mul_of_pos_left e hc).trans_lt hp
  have hz' : z<2^w := (Nat.le_mul_of_pos_left z (Nat.mul_pos hc he)).trans_lt h
  obtain ⟨i,hi,r,I⟩ := RecipeGreedyProductTM2.encoded_product hc' he' hp v
  have R0 : Related firstLayout Phase.first (fun _ => .second (.wire .read))
      (RecipeGreedyProductTM2.input C E v) (input R' C E Z v) := by
    refine ⟨rfl,rfl,?_⟩
    funext k; rw [firstView];cases k <;> rfl
  obtain ⟨f,F,FP,FF⟩ := halt_to_next firstLayout Phase.first (fun _ => .second (.wire .read))
    RecipeGreedyProductTM2.machine machine (fun _ => rfl) I R0
  have fFrame : f=owned R' C E Z P [] := by
    funext k
    cases k with
    | prefixWord => have z := congrFun FP RecipeGreedyProductTM2.Bank.left; rwa [firstView] at z
    | exchange => have z := congrFun FP RecipeGreedyProductTM2.Bank.right; rwa [firstView] at z
    | product => have z := congrFun FP RecipeGreedyProductTM2.Bank.out; rwa [firstView] at z
    | cap | reserve | total => exact FF _ (by intro k;cases k <;> decide +revert)
    | comp k => cases k <;> exact FF _ (by intro k;cases k <;> decide +revert)
    | prod k =>
      have p := congrFun FP k
      rw [firstView] at p
      cases k <;> first | exact p | exact FF _ (by intro j;cases j <;> decide +revert)
  rw [fFrame] at F
  obtain ⟨j,hj,u,J⟩ := RecipeGreedyProductTM2.encoded_product hp hz' h r
  have R1 : Related secondLayout Phase.second (fun _ => .compare (.packet ⟨.left,false⟩))
      (RecipeGreedyProductTM2.input P Z r)
      (⟨some (.second (.wire .read)),r,owned R' C E Z P []⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [secondView];cases k <;> rfl
  obtain ⟨g,G,GP,GF⟩ := halt_to_next secondLayout Phase.second (fun _ => .compare (.packet ⟨.left,false⟩))
    RecipeGreedyProductTM2.machine machine (fun _ => rfl) J R1
  have gFrame : g=owned R' C E Z P Y := by
    funext k
    cases k with
    | product => have z := congrFun GP RecipeGreedyProductTM2.Bank.left; rwa [secondView] at z
    | reserve => have z := congrFun GP RecipeGreedyProductTM2.Bank.right; rwa [secondView] at z
    | total => have z := congrFun GP RecipeGreedyProductTM2.Bank.out; rwa [secondView] at z
    | cap | prefixWord | exchange => exact GF _ (by intro k;cases k <;> decide +revert)
    | comp k => cases k <;> exact GF _ (by intro k;cases k <;> decide +revert)
    | prod k =>
      have p := congrFun GP k
      rw [secondView] at p
      cases k <;> first | exact p | exact GF _ (by intro j;cases j <;> decide +revert)
  rw [gFrame] at G
  obtain ⟨n,hn,N⟩ := RecipeCompareDrainTM2.encoded_comparison hR h u
  have R2 : Related compareLayout Phase.compare (fun r => .clearE (r.getD false))
      (RecipeStockTestTailTM2.initial R' Y u)
      (⟨some (.compare (.packet ⟨.left,false⟩)),u,owned R' C E Z P Y⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [compareView];cases k <;> rfl
  obtain ⟨q,Q,QP,QF⟩ := halt_to_next compareLayout Phase.compare (fun r => .clearE (r.getD false))
    RecipeStockTestTailTM2.machine machine (fun _ => rfl) N R2
  have qFrame : q=owned R' C E Z P [] := by
    funext k
    cases k with
    | cap => have z := congrFun QP RecipeStockTestTailTM2.Bank.cap; rwa [compareView] at z
    | total => have z := congrFun QP RecipeStockTestTailTM2.Bank.reserve; rwa [compareView] at z
    | prefixWord | exchange | reserve | product => exact QF _ (by intro k;cases k <;> decide +revert)
    | prod k => cases k <;> exact QF _ (by intro k;cases k <;> decide +revert)
    | comp k =>
      have p := congrFun QP k
      rw [compareView] at p
      cases k <;> first | exact p | exact QF _ (by intro j;cases j <;> decide +revert)
  rw [qFrame] at Q
  have hE := StackBankDrain.full_frame machine .exchange (.clearE flag) (.clearP flag)
    rfl (s := owned R' C E Z P []) (f := owned R' C [] Z P []) (some flag) rfl
    (by intro j h;cases j <;> first | rfl | exact False.elim (h rfl))
  have hP := StackBankDrain.full_frame machine .product (.clearP flag) (.done flag)
    rfl (s := owned R' C [] Z P []) (f := owned R' C [] Z [] []) none rfl
    (by intro j h;cases j <;> first | rfl | exact False.elim (h rfl))
  have stop : Ticks (TM2.step machine) 1 ⟨some (.done flag),none,owned R' C [] Z [] []⟩
      ⟨none,some flag,owned R' C [] Z [] []⟩ := ticks_one rfl
  have path := ticks_join (ticks_join (ticks_join (ticks_join (ticks_join F G) Q) hE) hP) stop
  refine ⟨_,?_,path⟩
  simp only [owned,E,P,bits_length]
  unfold price
  omega

end Patience.Orders.Query.RecipeGreedyTrialArithmeticTM2
