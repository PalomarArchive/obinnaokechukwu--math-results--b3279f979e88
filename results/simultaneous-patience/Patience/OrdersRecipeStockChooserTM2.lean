module
public import Patience.OrdersRecipeStockTestTM2
public import Patience.OrdersRecipeStockChooserMachine

/-! # Actual source stock chooser on standard physical stacks

The next trial reads the surviving unary candidate from its current
physical owner. The reserve traversal rebuilds the tested count in the
other owner; a real failed trial pops one token only after this handoff.
No search candidate or Boolean is supplied as an oracle. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeStockChooserTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Child := RecipeStockTestTM2.Bank
abbrev Bank := Bool ⊕ Child
abbrev Alphabet : Bank → Type
  | .inl _ => Unit
  | .inr k => RecipeStockTestTM2.Alphabet k
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Register := RecipeStockTestTM2.Register

inductive Phase
  | ready (a : Bool)
  | trial (a : Bool) (q : RecipeStockTestTM2.Phase)
  | lower (a : Bool)
  | done (a : Bool)

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def todoKey : Child := .inl (.inr .remaining)
def levelKey : Child := .inl (.inl RecipeReserveDescentTM2.levelKey)

def home (a : Bool) (k : Child) : Σ j : Bank, RecipeStockTestTM2.Alphabet k ≃ Alphabet j :=
  match k with
  | .inl (.inr .remaining) => ⟨.inl a,Equiv.refl Unit⟩
  | .inl (.inl (.inl (.inl (.inl .ell)))) => ⟨.inl (!a),Equiv.refl Unit⟩
  | k => ⟨.inr k,Equiv.refl _⟩

def slot (a : Bool) (k : Child) : Bank := (home a k).1

private theorem slot_cases (a : Bool) (k : Child) :
    slot a k=if k=todoKey then .inl a else if k=levelKey then .inl (!a) else .inr k := by
  cases k with
  | inl k =>
    cases k with
    | inl k =>
      cases k with
      | inl k =>
        cases k with
        | inl k =>
          cases k with
          | inl k => cases k <;> rfl
          | inr k => cases k <;> rfl
        | inr k => cases k <;> rfl
      | inr k => cases k <;> rfl
    | inr k => cases k <;> rfl
  | inr k => cases k <;> rfl

theorem slots_injective (a : Bool) : Injective (slot a) := by
  intro k l e
  rw [slot_cases,slot_cases] at e
  by_cases hk : k=todoKey <;> by_cases hl : l=todoKey <;>
    by_cases hk' : k=levelKey <;> by_cases hl' : l=levelKey <;>
    simp_all only [ite_true,ite_false,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq]
  all_goals cases a <;> simp_all

def layout (a : Bool) : Layout RecipeStockTestTM2.Alphabet Alphabet :=
  ⟨⟨slot a,slots_injective a⟩,fun k => (home a k).2⟩

def chooseNext (a : Bool) (r : Register) : Phase :=
  if r.getD false then .done (!a) else .lower (!a)

def machine : Phase → Stmt
  | .ready a => .peek (.inl a) (fun _ x => x.map (fun _ => false))
      (.goto (fun | some _ => .trial a (.reserve .ready) | none => .done a))
  | .trial a q => relocate (layout a) (Phase.trial a) (chooseNext a) (RecipeStockTestTM2.machine q)
  | .lower a => .pop (.inl a) (fun _ _ => none) (.goto (fun _ => .ready a))
  | .done a => .load (fun _ => some a) .halt

def owned (a : Bool) (n : List Unit) (t cap : List Bool) : Stacks
  | .inl b => if a=b then n else []
  | .inr k => RecipeStockTestTM2.terminal [] t cap k

def initial (a : Bool) (n : List Unit) (t cap : List Bool) (v : Register) : Cfg :=
  ⟨some (.ready a),v,owned a n t cap⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | ready | lower => exact le_rfl
  | trial a q => rw [machine,relocate_calls]; exact RecipeStockTestTM2.stack_calls q
  | done => exact Nat.zero_le _

private theorem prepare (a : Bool) (n : List Unit) (t cap : List Bool) (v : Register) :
    project (layout a) (owned a n t cap)=(RecipeStockTestTM2.initial n t cap v).stk := by
  funext k
  cases k with
  | inl k =>
    cases k with
    | inl k =>
      cases k with
      | inl k =>
        cases k with
        | inl k =>
          cases k with
          | inl k => cases a <;> cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
          | inr k => cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
        | inr k => cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
      | inr k => cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
    | inr k => cases a <;> cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
  | inr k => cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

private theorem reconcile (a : Bool) (n : List Unit) (t cap : List Bool) (s : Stacks)
    (hP : project (layout a) s=RecipeStockTestTM2.terminal n t cap)
    (hF : ∀ k, (∀ j, k≠slot a j) → s k=owned a n t cap k) :
    s=owned (!a) n t cap := by
  have hOld := congrFun hP todoKey
  have hNew := congrFun hP levelKey
  funext k
  cases k with
  | inl k =>
    cases a <;> cases k
    · change List.map id (s (.inl false))=[] at hOld
      rwa [List.map_id_fun] at hOld
    · change List.map id (s (.inl true))=n at hNew
      rwa [List.map_id_fun] at hNew
    · change List.map id (s (.inl false))=n at hNew
      rwa [List.map_id_fun] at hNew
    · change List.map id (s (.inl true))=[] at hOld
      rwa [List.map_id_fun] at hOld
  | inr k =>
    by_cases h : k=todoKey ∨ k=levelKey
    · have ne : ∀ j, (Sum.inr k : Bank)≠slot a j := by
        intro j e
        rcases h with h|h <;> subst k
        all_goals
          cases j with
          | inl j =>
            cases j with
            | inl j =>
              cases j with
              | inl j =>
                cases j with
                | inl j =>
                  cases j with
                  | inl j => cases j <;> cases e
                  | inr j => cases j <;> cases e
                | inr j => cases j <;> cases e
              | inr j => cases j <;> cases e
            | inr j => cases j <;> cases e
          | inr j => cases e
      exact hF _ ne
    · have not_todo : k≠todoKey := fun e => h (.inl e)
      have not_level : k≠levelKey := fun e => h (.inr e)
      have e := congrFun hP k
      cases k with
      | inl k =>
        cases k with
        | inl k =>
          cases k with
          | inl k =>
            cases k with
            | inl k =>
              cases k with
              | inl k =>
                cases k with
                | ell => exact False.elim (not_level rfl)
                | _ => change List.map id _=_ at e; rw [List.map_id_fun] at e;exact e
              | inr k =>
                cases k with
                | inl k => cases k <;> (change List.map id _=_ at e; rw [List.map_id_fun] at e;exact e)
                | inr k => cases k <;> (change List.map id _=_ at e; rw [List.map_id_fun] at e;exact e)
            | inr k => cases k <;> (change List.map id _=_ at e; rw [List.map_id_fun] at e;exact e)
          | inr k => cases k <;> (change List.map id _=_ at e; rw [List.map_id_fun] at e;exact e)
        | inr k =>
          cases k with
          | remaining => exact False.elim (not_todo rfl)
          | _ => change List.map id _=_ at e; rw [List.map_id_fun] at e;exact e
      | inr k => cases k <;> (change List.map id _=_ at e; rw [List.map_id_fun] at e;exact e)

theorem trial_once (L R n : ℕ) (hn : n+1≤L) (t : List Bool) (ht : t.length=W L R)
    (a : Bool) (v : Register) :
    let w := W L R
    let b := (testStock L R (n+1)).1
    ∃ k≤7*w+9+(n+1)*RecipeReserveTM2.levelMajorant w L+RecipeStockTestTailTM2.price w,
      Ticks (TM2.step machine) k (initial a (List.replicate (n+1) ()) t (bits w R) v)
        ⟨some (chooseNext a (some b)),some b,owned (!a) (List.replicate (n+1) ()) t (bits w R)⟩ := by
  intro w b
  let u := List.replicate (n+1) ()
  let cap := bits w R
  have peek : Ticks (TM2.step machine) 1 (initial a u t cap v)
      ⟨some (.trial a (.reserve .ready)),some false,owned a u t cap⟩ := by
    cases a <;> exact ticks_one rfl
  have h0 : Related (layout a) (Phase.trial a) (chooseNext a)
      (RecipeStockTestTM2.initial u t cap (some false))
      (⟨some (.trial a (.reserve .ready)),some false,owned a u t cap⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    exact prepare a u t cap _
  obtain ⟨k,hk,hK⟩ := RecipeStockTestTM2.encoded_testStock L R (n+1) hn t ht (some false)
  obtain ⟨s,hT,hP,hF⟩ := halt_to_next (layout a) (Phase.trial a) (chooseNext a)
    RecipeStockTestTM2.machine machine (fun _ => rfl) hK h0
  have eq := reconcile a u t cap s hP hF
  rw [eq] at hT
  have hX := ticks_join peek hT
  change k≤7*w+7+(n+1)*RecipeReserveTM2.levelMajorant w L+RecipeStockTestTailTM2.price w+1 at hk
  exact ⟨_,by omega,hX⟩

theorem decrement (a b : Bool) (n : ℕ) (t cap : List Bool) :
    Ticks (TM2.step machine) 1
      ⟨some (.lower a),some b,owned a (List.replicate (n+1) ()) t cap⟩
      ⟨some (.ready a),none,owned a (List.replicate n ()) t cap⟩ := by
  apply ticks_one
  simp only [TM2.step,machine,TM2.stepAux,Option.some.injEq]
  congr 1;funext k
  cases a <;> cases k with
  | inl k => cases k <;> rfl
  | inr k => rfl

def attempt (w L : ℕ) :=
  7*w+10+L*RecipeReserveTM2.levelMajorant w L+RecipeStockTestTailTM2.price w

def price (w L n : ℕ) := n*attempt w L+2

theorem encoded_choose (L R n : ℕ) (hn : n≤L) (t : List Bool) (ht : t.length=W L R)
    (a : Bool) (v : Register) :
    let w := W L R
    let d := (chooseDigit (testStock L R) n).1
    ∃ k≤price w L n, ∃ e,
      Ticks (TM2.step machine) k (initial a (List.replicate n ()) t (bits w R) v)
        ⟨none,some e,owned e (List.replicate d ()) t (bits w R)⟩ := by
  let w := W L R
  let cap := bits w R
  change ∃ k≤price w L n, ∃ e, Ticks (TM2.step machine) k
    (initial a (List.replicate n ()) t cap v)
    ⟨none,some e,owned e (List.replicate (chooseDigit (testStock L R) n).1 ()) t cap⟩
  induction n generalizing a v with
  | zero =>
    have h : Ticks (TM2.step machine) 2 (initial a [] t cap v)
        ⟨none,some a,owned a [] t cap⟩ := by
      cases a <;> exact .cons rfl (ticks_one rfl)
    have hchoose : (chooseDigit (testStock L R) 0).1=0 := rfl
    rw [hchoose]
    have hb : 2≤price w L 0 := by simp only [price,Nat.zero_mul,Nat.zero_add,Nat.le_refl]
    exact ⟨2,hb,a,h⟩
  | succ n ih =>
    let b := (testStock L R (n+1)).1
    let u := List.replicate (n+1) ()
    obtain ⟨k,hk,hK⟩ := trial_once L R n hn t ht a v
    change k≤7*w+9+(n+1)*RecipeReserveTM2.levelMajorant w L+RecipeStockTestTailTM2.price w at hk
    have hA : k+1≤attempt w L := by
      have hMul := Nat.mul_le_mul_right (RecipeReserveTM2.levelMajorant w L) hn
      unfold attempt
      omega
    cases hb : b with
    | true =>
      have hTrue : (testStock L R (n+1)).1=true := hb
      rw [hTrue] at hK
      have hStop : Ticks (TM2.step machine) 1 ⟨some (.done (!a)),some true,owned (!a) u t cap⟩
          ⟨none,some (!a),owned (!a) u t cap⟩ := ticks_one rfl
      have hDone := ticks_join hK hStop
      have hc : (chooseDigit (testStock L R) (n+1)).1=n+1 := by
        simp only [chooseDigit,hTrue,ite_true]
      rw [hc]
      refine ⟨k+1,?_ ,!a,hDone⟩
      unfold price
      rw [Nat.succ_mul]
      omega
    | false =>
      have hFalse : (testStock L R (n+1)).1=false := hb
      rw [hFalse] at hK
      have hc : (chooseDigit (testStock L R) (n+1)).1=(chooseDigit (testStock L R) n).1 := by
        simp only [chooseDigit,hFalse,Bool.false_eq_true,ite_false]
      rw [hc]
      have hD := decrement (!a) false n t cap
      obtain ⟨j,hj,e,hJ⟩ := ih (by omega) (!a) none
      have hQ := ticks_join hK hD
      have hS := ticks_join hQ hJ
      refine ⟨k+1+j,?_,e,hS⟩
      unfold price at hj ⊢
      rw [Nat.succ_mul]
      omega

theorem encoded_depth (A R : ℕ) (t : List Bool) (ht : t.length=W (lastLevel A R+1) R)
    (a : Bool) (v : Register) :
    let L := lastLevel A R+1
    let w := W L R
    ∃ k≤price w L L, ∃ e,
      Ticks (TM2.step machine) k (initial a (List.replicate L ()) t (bits w R) v)
        ⟨none,some e,owned e (List.replicate (depth A R) ()) t (bits w R)⟩ := by
  intro L w
  obtain ⟨k,hk,e,hK⟩ := encoded_choose L R L le_rfl t ht a v
  have h : (chooseDigit (testStock L R) L).1=depth A R := (plannedDepth_spec A R).1
  rw [h] at hK
  exact ⟨k,hk,e,hK⟩

end Patience.Orders.Query.RecipeStockChooserTM2
