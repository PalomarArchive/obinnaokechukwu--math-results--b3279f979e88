module
public import Patience.OrdersRectangleRawCapTM2
public import Patience.OrdersChosenOrderStockInitOwnership

/-! Actual raw large rectangle through the stock initializer. The fixed
cap output is the stock input owner, and only the finite register is
reset in a charged step. All other original raw words are framed. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleRawStockTM2
open Turing Function Patience.Orders.Binary
open StackLinker StackActiveLinker ConditionalTM2 CountedStackCompiler
abbrev Register := RectangleRawCapTM2.Register
inductive Bank | rawCap (b : RectangleRawCapTM2.Bank) | stock (b : ChosenOrderStockInitTM2.Bank)
deriving DecidableEq
abbrev Alphabet : Bank → Type
 | .rawCap b => RectangleRawCapTM2.Alphabet b
 | .stock b => ChosenOrderStockInitTM2.Alphabet b
abbrev Stacks := ∀ b : Bank, List (Alphabet b)
inductive Phase | rawCap (p : RectangleRawCapTM2.Phase) | stock (selected : Bool) (p : ChosenOrderStockInitTM2.Phase)
  | done (selected : Bool) | bad
instance : Inhabited Phase := ⟨.rawCap (.raw (.front (.choose,.left false)))⟩
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def rawLayout : Layout RectangleRawCapTM2.Alphabet Alphabet :=
  ⟨⟨Bank.rawCap,fun _ _ h=>Bank.rawCap.inj h⟩,fun _=>Equiv.refl _⟩
def capBank : Bank := .rawCap (.cap (.post .out))
def stockKey : ChosenOrderStockInitTM2.Bank := .inl (.inl (.inl (.inl (.inl (.inl (.inl .original))))))
def stockSlot (b : ChosenOrderStockInitTM2.Bank) : Bank :=
  if b=stockKey then capBank else .stock b
def stockLayout : Layout ChosenOrderStockInitTM2.Alphabet Alphabet :=
  ⟨⟨stockSlot,by
    intro a b h
    unfold stockSlot at h
    by_cases ha : a=stockKey <;> by_cases hb : b=stockKey <;> simp_all [capBank]⟩,
    fun b => by
      change ChosenOrderStockInitTM2.Alphabet b ≃ Alphabet (stockSlot b)
      unfold stockSlot
      split
      · rename_i h
        subst b; exact Equiv.refl Bool
      · exact Equiv.refl _⟩

def machine (A : ℕ) : Phase → Stmt
  | .rawCap (.cap b (.done _)) => .load (fun _=>none) (.goto (fun _=>.stock b default))
  | .rawCap p => relocate rawLayout Phase.rawCap (fun _=>.bad) (RectangleRawCapTM2.machine p)
  | .stock b p => relocate stockLayout (Phase.stock b) (fun _=>.done b) (ChosenOrderStockInitTM2.machine A p)
  | .done _ | .bad => .halt

theorem stack_calls (A : ℕ) (p : Phase) : stackCalls (machine A p)≤max (A+1) 2 := by
  cases p with
  | rawCap p => cases p with
    | raw p => simp only [machine,relocate_calls]; exact (RectangleRawCapTM2.stack_calls _).trans (le_max_right ..)
    | cap b p => cases p <;> first | (simp only [machine,relocate_calls]; exact (RectangleRawCapTM2.stack_calls _).trans (le_max_right ..)) | exact Nat.zero_le _
    | bad => simp only [machine,relocate_calls]; exact (RectangleRawCapTM2.stack_calls _).trans (le_max_right ..)
  | stock b p => simp only [machine,relocate_calls]; exact ChosenOrderStockInitTM2.stack_calls A p
  | done _ | bad => exact Nat.zero_le _

def lifted (s : RectangleRawCapTM2.Stacks) : Stacks
  | .rawCap b => s b
  | .stock _ => []
def input (w m n rank q i j : ℕ) (v : Register) : Cfg :=
  ⟨some (.rawCap (.raw (.front (.choose,.left false)))),v,
    lifted (RectangleRawCapTM2.input w m n rank q i j v).stk⟩

private theorem raw_code (A : ℕ) (p : RectangleRawCapTM2.Phase) (v : Register)
    (s : RectangleRawCapTM2.Stacks) (u : RectangleRawCapTM2.Cfg)
    (h : TM2.step RectangleRawCapTM2.machine ⟨some p,v,s⟩=some u) (hu : u.l≠none) :
    machine A (.rawCap p)=relocate rawLayout Phase.rawCap (fun _=>.bad) (RectangleRawCapTM2.machine p) := by
  cases p with
  | raw _ | bad => rfl
  | cap b p =>
    cases p <;> try rfl
    change some (⟨none,v,s⟩ : RectangleRawCapTM2.Cfg)=some u at h
    cases h
    exact False.elim (hu rfl)

private theorem lifted_project (s : RectangleRawCapTM2.Stacks) :
    project rawLayout (lifted s)=s := by
  funext b
  change List.map id _ = _
  rw [List.map_id_fun]
  rfl

def price (A w : ℕ) := RectangleRawCapTM2.price w+1+ChosenOrderStockInitTM2.widthTicks A (w+8)

/-- Exact initialized selected-order stock, not an arbitrary stock
model. Actual both unary exponent owners and the dyadic product and
retained canonical cap are given by projection of physical stacks. -/
theorem physical_large_stock {A w m n rank i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1)
    (q : ℕ) (v : Register) :
    let T := min m n-rank+1
    let b := decide (n≤m)
    let R := Query.cap T
    let L := lastLevel A R+1
    let W := W L R
    let D := depth A R
    let E := Nat.log 2 (R/stock D)
    let raw := RectangleRawSimpleTM2.rawOwned w m n rank q i j
      (RectangleRawSimpleTM2.spanValues w (min m n) rank) []
    ∃ k≤price A w, ∃ s : Stacks, ∃ d : Bool,
      Ticks (TM2.step (machine A)) k (input w m n rank q i j v)
        ⟨some (.done b),some d,s⟩ ∧
      ChosenOrderStockInitTM2.retainedDepth (project stockLayout s)=List.replicate D () ∧
      ChosenOrderStockInitTM2.productOut (project stockLayout s) d=bits W (2^E) ∧
      ChosenOrderStockInitTM2.exponentOut (project stockLayout s) false++
        ChosenOrderStockInitTM2.exponentOut (project stockLayout s) true=List.replicate E () ∧
      (ChosenOrderStockInitTM2.exponentOut (project stockLayout s) false=[] ∨
        ChosenOrderStockInitTM2.exponentOut (project stockLayout s) true=[]) ∧
      (project stockLayout s) (.inl ChosenOrderStockInitTM2.oldTemplate)=List.replicate W false ∧
      (project stockLayout s) (.inl ChosenOrderStockInitTM2.oldCap)=bits W R ∧
      (∀ u : RectangleRawSimpleTM2.Bank, RectangleRawCapTM2.Bank.raw u≠RectangleRawCapTM2.spanBank →
        s (.rawCap (.raw u))=raw u) := by
  dsimp only
  let T := min m n-rank+1
  let b := decide (n≤m)
  let R := Query.cap T
  have hN : min m n<2^w := (min_le_left ..).trans_lt hm
  have hw : 2^(w+8)=2^w*256 := by rw [pow_add]; rfl
  have hR : R<2^(w+8) := by
    have ha : 4*(T-3)+1<2^(w+8) := by unfold T; omega
    have hr := Nat.sqrt_le_self (4*(T-3)+1)
    unfold R Query.cap
    omega
  obtain ⟨k,hK,g,z,s,h,hOut,hFrame⟩ := RectangleRawCapTM2.physical_large_cap hm hn hk hi hj hL q v
  let t := lifted s
  have hRel : Related rawLayout Phase.rawCap (fun _=>.bad)
      (RectangleRawCapTM2.input w m n rank q i j v) (input w m n rank q i j v) :=
    ⟨rfl,rfl,lifted_project _⟩
  obtain ⟨d,hD,hP,hF⟩ := relocate_active rawLayout Phase.rawCap (fun _=>.bad)
      RectangleRawCapTM2.machine (machine A) (raw_code A) h (by simp) hRel
  have hS : d.stk=t := by
    funext j
    cases j with
    | rawCap u =>
      exact (List.map_injective_iff.mpr (rawLayout.symbols u).symm.injective) (congrFun (hP.2.2.trans (lifted_project _).symm) u)
    | stock _ => exact hF _ (fun u e=>by cases e)
  have hD' : d=⟨some (.rawCap (.cap b (.done g))),z,t⟩ := by
    rcases d with ⟨pc,r,s⟩
    obtain ⟨hp,hv,_⟩ := hP
    change pc=some (.rawCap (.cap b (.done g))) at hp
    change r=z at hv
    change s=t at hS
    subst pc; subst r; subst s; rfl
  rw [hD'] at hD
  have hSwitch : Ticks (TM2.step (machine A)) 1 ⟨some (.rawCap (.cap b (.done g))),z,t⟩
      ⟨some (.stock b default),none,t⟩ := ticks_one rfl
  obtain ⟨l,hl,s',d,h',hDepth,hProduct,hExponents,hOther,hTemplate,hCap⟩ :=
      ChosenOrderStockInitTM2.encoded_stock_init_both (A:=A) hR
  have hRel' : Related stockLayout (Phase.stock b) (fun _=>.done b)
      (ChosenOrderStockInitTM2.input (bits (w+8) R)) ⟨some (.stock b default),none,t⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext u
    by_cases h : u=stockKey
    · subst u
      change List.map id (s (.cap (.post .out))) = _
      rw [List.map_id_fun,hOut]
      simp [ChosenOrderStockInitTM2.input,TM2.init,stockKey,R,T]
    · have hEmpty : ∀ j : Bank, j=Bank.stock u → t j=[] := by
        intro j he; subst j; rfl
      have hs : stockLayout.slot u=Bank.stock u := by
        change stockSlot u=Bank.stock u
        simp [stockSlot,h]
      change List.map _ (t (stockLayout.slot u)) = _
      rw [hEmpty _ hs]
      change [] = (ChosenOrderStockInitTM2.input (bits (w+8) R)).stk u
      have hh : u ≠ stockKey := h
      simp only [ChosenOrderStockInitTM2.input,TM2.init]
      unfold stockKey at hh
      exact (Function.update_of_ne (β:=fun k=>List (ChosenOrderStockInitTM2.Alphabet k)) hh (bits (w+8) R) (fun _=>[])).symm
  obtain ⟨u,hU,hProj,hF'⟩ := halt_to_next stockLayout (Phase.stock b) (fun _=>.done b)
      (ChosenOrderStockInitTM2.machine A) (machine A) (fun _=>rfl) h' hRel'
  refine ⟨k+1+l,?_,u,d,ticks_join (ticks_join hD hSwitch) hU,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Nat.add_le_add (Nat.add_le_add_right hK 1) hl
  · rwa [hProj]
  · rwa [hProj]
  · rwa [hProj]
  · rwa [hProj]
  · rwa [hProj]
  · rwa [hProj]
  · intro j hj
    refine (hF' (.rawCap (.raw j)) (fun x he=>?_)).trans (hFrame j hj)
    by_cases h : x=stockKey <;> simp [stockLayout,stockSlot,h,capBank] at he

end Patience.Orders.Query.RectangleRawStockTM2
