module
public import Patience.OrdersRecipeReserveTM2
public import Patience.OrdersRecipeStockTestTailTM2

/-! # Exact complete source stock trial on physically owned banks
The reserve traversal is computed, then its currently owning result
directly feeds the original prepared stock conditional. The finite flag
and preserved trial controls are returned with every scratch bank empty. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeStockTestTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Prev := RecipeReserveTM2.Bank
abbrev Tail := RecipeStockTestTailTM2.Bank
abbrev Bank := Prev ⊕ Tail

abbrev Alphabet : Bank → Type
  | .inl k => RecipeReserveTM2.Alphabet k
  | .inr k => RecipeStockTestTailTM2.Alphabet k

abbrev Register := RecipeReserveTM2.Register
abbrev Stacks := ∀ k : Bank,List (Alphabet k)

inductive Phase
  | reserve (q : RecipeReserveTM2.Phase)
  | test (a : Bool) (q : RecipeStockTestTailTM2.Phase)
  | done

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def owner (a : Bool) : Prev := if a then .inr .a1 else .inr .a0

def slot (a : Bool) : Tail → Bank
  | .reserve => .inl (owner a)
  | k => .inr k

def reserveLayout : Layout RecipeReserveTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def testLayout (a : Bool) : Layout RecipeStockTestTailTM2.Alphabet Alphabet :=
  ⟨⟨slot a,by intro k l h;cases a <;> cases k <;> cases l <;> simp_all [slot,owner]⟩,
    fun k => match k with
      | .reserve => by cases a <;> exact Equiv.refl Bool
      | .cap | .saveL | .saveR | .rev | .packet | .original | .diff | .selected => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .reserve q => relocate reserveLayout Phase.reserve
      (fun r => .test (r.getD false) (.packet ⟨.left,false⟩)) (RecipeReserveTM2.machine q)
  | .test a q => relocate (testLayout a) (Phase.test a) (fun _ => .done) (RecipeStockTestTailTM2.machine q)
  | .done => .halt

def owned (s : RecipeReserveTM2.Stacks) (cap : List Bool) : Stacks
  | .inl k => s k
  | .inr .cap => cap
  | .inr _ => []

def initial (n : List Unit) (t cap : List Bool) (v : Register) : Cfg :=
  ⟨some (.reserve .ready),v,owned (RecipeReserveTM2.frame [] t [] n [] false []) cap⟩

def terminal (n : List Unit) (t cap : List Bool) : Stacks :=
  owned (RecipeReserveTM2.frame n t [] [] [] false []) cap

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | reserve q => rw [machine,relocate_calls]; exact RecipeReserveTM2.stack_calls q
  | test a q => rw [machine,relocate_calls]; exact RecipeStockTestTailTM2.stack_calls q
  | done => exact Nat.zero_le _

private theorem reserveView (s : Stacks) (k : Prev) : project reserveLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem trialView (s : Stacks) (a : Bool) (k : Tail) :
    project (testLayout a) s k=(match k with
      | .reserve => if a then s (.inl (.inr .a1)) else s (.inl (.inr .a0))
      | k => s (.inr k)) := by
  cases a <;> cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

def price (w n : ℕ) := RecipeReserveTM2.slicePrice w 0 n+2+RecipeStockTestTailTM2.price w+1

theorem encoded_trial {w : ℕ} (n R : ℕ) (t : List Bool) (ht : t.length=w)
    (hR : R<2^w) (hn : stock n<2^w) (v : Register) :
    ∃ k≤price w n, Ticks (TM2.step machine) k (initial (List.replicate n ()) t (bits w R) v)
      ⟨none,some (decide (stock n≤R)),terminal (List.replicate n ()) t (bits w R)⟩ := by
  let u := List.replicate n ()
  let cap := bits w R
  let x := bits w (stock n)
  let b := decide (stock n≤R)
  let ini := initial u t cap v
  have h0 : Related reserveLayout Phase.reserve (fun r => .test (r.getD false) (.packet ⟨.left,false⟩))
      (RecipeReserveTM2.initial 0 n t v) ini := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [reserveView];rfl
  have hFit : reserve 0 n<2^w := by simpa only [reserve_zero] using hn
  obtain ⟨i,hi,a,hI⟩ := RecipeReserveTM2.encoded_reserve t ht 0 n v hFit
  simp only [Nat.zero_add,reserve_zero] at hI
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next reserveLayout Phase.reserve
    (fun r => .test (r.getD false) (.packet ⟨.left,false⟩))
    RecipeReserveTM2.machine machine (fun _ => rfl) hI h0
  have hReserve (k : Prev) : s (.inl k)=RecipeReserveTM2.frame u t [] [] [] a x k := by
    have e := congrFun hP k
    rwa [reserveView] at e
  have hOuter (k : Tail) : s (.inr k)=ini.stk (.inr k) := hF _ (by intro j en;cases en)
  have h1 : Related (testLayout a) (Phase.test a) (fun _ => .done)
      (RecipeStockTestTailTM2.initial cap x (some a))
      (⟨some (.test a (.packet ⟨.left,false⟩)),some a,s⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [trialView]
    cases k with
    | reserve => cases a <;> exact hReserve _
    | _ => exact hOuter _
  obtain ⟨j,hj,hJ⟩ := RecipeStockTestTailTM2.encoded_trial_tail hR hn (some a)
  obtain ⟨f,hT,hQ,hG⟩ := halt_to_next (testLayout a) (Phase.test a) (fun _ => .done)
    RecipeStockTestTailTM2.machine machine (fun _ => rfl) hJ h1
  have hm : f=terminal u t cap := by
    funext k
    cases k with
    | inl k =>
      by_cases he : k=owner a
      · subst k
        have e := congrFun hQ RecipeStockTestTailTM2.Bank.reserve
        rw [trialView] at e
        cases a <;> exact e
      · have ne : ∀ j, Sum.inl k≠slot a j := by
          intro j;cases j <;> intro eq <;> first | exact he (Sum.inl_injective eq) | cases eq
        have e : f (.inl k)=RecipeReserveTM2.frame u t [] [] [] a x k :=
          (hG _ ne).trans (hReserve k)
        cases k with
        | inl k => exact e
        | inr k =>
          cases k with
          | a0 => cases a with | false => exact False.elim (he rfl) | true => exact e
          | a1 => cases a with | false => exact e | true => exact False.elim (he rfl)
          | _ => exact e
    | inr k =>
      cases k with
      | reserve => exact (hG _ (by intro k;cases a <;> cases k <;> intro eq <;> cases eq)).trans (hOuter _)
      | cap => have e := congrFun hQ RecipeStockTestTailTM2.Bank.cap; rwa [trialView] at e
      | saveL => have e := congrFun hQ RecipeStockTestTailTM2.Bank.saveL; rwa [trialView] at e
      | saveR => have e := congrFun hQ RecipeStockTestTailTM2.Bank.saveR; rwa [trialView] at e
      | rev => have e := congrFun hQ RecipeStockTestTailTM2.Bank.rev; rwa [trialView] at e
      | packet => have e := congrFun hQ RecipeStockTestTailTM2.Bank.packet; rwa [trialView] at e
      | original => have e := congrFun hQ RecipeStockTestTailTM2.Bank.original; rwa [trialView] at e
      | diff => have e := congrFun hQ RecipeStockTestTailTM2.Bank.diff; rwa [trialView] at e
      | selected => have e := congrFun hQ RecipeStockTestTailTM2.Bank.selected; rwa [trialView] at e
  rw [hm] at hT
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,some b,terminal u t cap⟩
      ⟨none,some b,terminal u t cap⟩ := ticks_one rfl
  have hV := ticks_join hS hT
  have hW := ticks_join hV stop
  refine ⟨_,?_,hW⟩
  unfold price
  omega

theorem encoded_testStock (L R n : ℕ) (hn : n≤L) (t : List Bool) (ht : t.length=W L R)
    (v : Register) :
    ∃ k≤7*(W L R)+7+n*RecipeReserveTM2.levelMajorant (W L R) L+
        RecipeStockTestTailTM2.price (W L R)+1,
      Ticks (TM2.step machine) k (initial (List.replicate n ()) t (bits (W L R) R) v)
        ⟨none,some (testStock L R n).1,terminal (List.replicate n ()) t (bits (W L R) R)⟩ := by
  have hf := reserveCode_width 0 n L (by simpa only [Nat.zero_add] using hn)
  rw [reserveCode_val,reserve_zero] at hf
  have hs := hf.trans_le (Nat.pow_le_pow_right (by decide) (stockWidth L R))
  obtain ⟨k,hk,hK⟩ := encoded_trial n R t ht (capWidth L R) hs v
  rw [(testStock_spec L R n hn).1]
  have hb := RecipeReserveTM2.slice_price_le (W L R) 0 n L (by simpa only [Nat.zero_add] using hn)
  refine ⟨k,?_,hK⟩
  unfold price at hk
  omega

end Patience.Orders.Query.RecipeStockTestTM2
