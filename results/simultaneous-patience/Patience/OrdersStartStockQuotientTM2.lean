module
public import Patience.OrdersRecipeReserveTM2
public import Patience.OrdersStartStockQuotientTailTM2

/-! # Actual complete startStock quotient
Generate the real reserve by source traversal and move its actual owner
into the real width/long-division tail, retaining the selected unary
count and template. No prepared reserve is supplied to this endpoint. -/
@[expose] public section
namespace Patience.Orders.Query.StartStockQuotientTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Prev := RecipeReserveTM2.Bank
abbrev Tail := StartStockQuotientTailTM2.Bank
abbrev Bank := Prev ⊕ Tail

abbrev Alphabet : Bank → Type
  | .inl k => RecipeReserveTM2.Alphabet k
  | .inr k => StartStockQuotientTailTM2.Alphabet k

abbrev Register := RecipeReserveTM2.Register
abbrev Stacks := ∀ k : Bank,List (Alphabet k)

inductive Phase
  | reserve (q : RecipeReserveTM2.Phase)
  | test (a : Bool) (q : StartStockQuotientTailTM2.Phase)
  | done

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def owner (a : Bool) : Prev := if a then .inr .a1 else .inr .a0

def slot (a : Bool) : Tail → Bank
  | .stock => .inl (owner a)
  | k => .inr k

def reserveLayout : Layout RecipeReserveTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def testLayout (a : Bool) : Layout StartStockQuotientTailTM2.Alphabet Alphabet :=
  ⟨⟨slot a,by intro k l h;cases a <;> cases k <;> cases l <;> simp_all [slot,owner]⟩,
    fun k => match k with
      | .stock => by cases a <;> exact Equiv.refl Bool
      | .count => Equiv.refl Unit
      | .cap | .wide | .wideScratch | .capScratch | .capRev | .quotient | .remainder |
        .save | .packet | .inner _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .reserve q => relocate reserveLayout Phase.reserve
      (fun r => .test (r.getD false) (.widen (.scan,1))) (RecipeReserveTM2.machine q)
  | .test a q => relocate (testLayout a) (Phase.test a) (fun _ => .done) (StartStockQuotientTailTM2.machine q)
  | .done => .halt

def owned (s : RecipeReserveTM2.Stacks) (cap : List Bool) : Stacks
  | .inl k => s k
  | .inr .cap => cap
  | .inr _ => []

def initial (n : List Unit) (t cap : List Bool) (v : Register) : Cfg :=
  ⟨some (.reserve .ready),v,owned (RecipeReserveTM2.frame [] t [] n [] false []) cap⟩

def terminal (n : List Unit) (t cap divisor q r : List Bool) (width : List Unit) : Stacks
  | .inl k => RecipeReserveTM2.frame n t [] [] [] false [] k
  | .inr k => StartStockQuotientTailTM2.owned cap [] divisor q r width k

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | reserve q => rw [machine,relocate_calls]; exact RecipeReserveTM2.stack_calls q
  | test a q => rw [machine,relocate_calls]; exact StartStockQuotientTailTM2.stack_calls q
  | done => exact Nat.zero_le _

private theorem reserveView (s : Stacks) (k : Prev) : project reserveLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private def testBank (s : Stacks) (a : Bool) : ∀ k : Tail,List (StartStockQuotientTailTM2.Alphabet k)
  | .stock => if a then s (.inl (.inr .a1)) else s (.inl (.inr .a0))
  | k => s (.inr k)

private theorem trialView (s : Stacks) (a : Bool) (k : Tail) :
    project (testLayout a) s k=testBank s a k := by
  cases a <;> cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

def price (w n : ℕ) := RecipeReserveTM2.slicePrice w 0 n+2+StartStockQuotientTailTM2.price w+1

theorem encoded_quotient {w : ℕ} (n R : ℕ) (t : List Bool) (ht : t.length=w)
    (hR : R<2^w) (hn : stock n<2^w) (v : Register) :
    ∃ k≤price w n, ∃ z, Ticks (TM2.step machine) k
      (initial (List.replicate n ()) t (bits w R) v)
      ⟨none,z,terminal (List.replicate n ()) t (bits w R) (bits (w+1) (stock n))
        (bits w (R/stock n)) (bits (w+1) (R%stock n)) (List.replicate (w+1) ())⟩ := by
  let u := List.replicate n ()
  let cap := bits w R
  let x := bits w (stock n)
  let div := bits (w+1) (stock n)
  let q := bits w (R/stock n)
  let r := bits (w+1) (R%stock n)
  let width := List.replicate (w+1) ()
  let ini := initial u t cap v
  have h0 : Related reserveLayout Phase.reserve (fun r => .test (r.getD false) (.widen (.scan,1)))
      (RecipeReserveTM2.initial 0 n t v) ini := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [reserveView];rfl
  have hFit : reserve 0 n<2^w := by simpa only [reserve_zero] using hn
  have hp : 0<stock n := by simpa only [reserve_zero] using reserve_pos 0 n
  obtain ⟨i,hi,a,hI⟩ := RecipeReserveTM2.encoded_reserve t ht 0 n v hFit
  simp only [Nat.zero_add,reserve_zero] at hI
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next reserveLayout Phase.reserve
    (fun r => .test (r.getD false) (.widen (.scan,1)))
    RecipeReserveTM2.machine machine (fun _ => rfl) hI h0
  have hReserve (k : Prev) : s (.inl k)=RecipeReserveTM2.frame u t [] [] [] a x k := by
    have e := congrFun hP k
    rwa [reserveView] at e
  have hOuter (k : Tail) : s (.inr k)=ini.stk (.inr k) := hF _ (by intro j en;cases en)
  have h1 : Related (testLayout a) (Phase.test a) (fun _ => .done)
      (StartStockQuotientTailTM2.initial cap x (some a))
      (⟨some (.test a (.widen (.scan,1))),some a,s⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [trialView]
    cases k with
    | stock => cases a <;> exact hReserve _
    | _ => exact hOuter _
  obtain ⟨j,hj,z,hJ⟩ := StartStockQuotientTailTM2.encoded_quotient_tail hR hn hp (some a)
  obtain ⟨f,hT,hQ,hG⟩ := halt_to_next (testLayout a) (Phase.test a) (fun _ => .done)
    StartStockQuotientTailTM2.machine machine (fun _ => rfl) hJ h1
  have hm : f=terminal u t cap div q r width := by
    funext k
    cases k with
    | inl k =>
      by_cases he : k=owner a
      · subst k
        have e := congrFun hQ StartStockQuotientTailTM2.Bank.stock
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
      | stock => exact (hG _ (by intro k;cases a <;> cases k <;> intro eq <;> cases eq)).trans (hOuter _)
      | cap => have e := congrFun hQ StartStockQuotientTailTM2.Bank.cap; rwa [trialView] at e
      | count => have e := congrFun hQ StartStockQuotientTailTM2.Bank.count; rwa [trialView] at e
      | wide => have e := congrFun hQ StartStockQuotientTailTM2.Bank.wide; rwa [trialView] at e
      | wideScratch => have e := congrFun hQ StartStockQuotientTailTM2.Bank.wideScratch; rwa [trialView] at e
      | capScratch => have e := congrFun hQ StartStockQuotientTailTM2.Bank.capScratch; rwa [trialView] at e
      | capRev => have e := congrFun hQ StartStockQuotientTailTM2.Bank.capRev; rwa [trialView] at e
      | quotient => have e := congrFun hQ StartStockQuotientTailTM2.Bank.quotient; rwa [trialView] at e
      | remainder => have e := congrFun hQ StartStockQuotientTailTM2.Bank.remainder; rwa [trialView] at e
      | save => have e := congrFun hQ StartStockQuotientTailTM2.Bank.save; rwa [trialView] at e
      | packet => have e := congrFun hQ StartStockQuotientTailTM2.Bank.packet; rwa [trialView] at e
      | inner k => have e := congrFun hQ (StartStockQuotientTailTM2.Bank.inner k); rwa [trialView] at e
  rw [hm] at hT
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,z,terminal u t cap div q r width⟩
      ⟨none,z,terminal u t cap div q r width⟩ := ticks_one rfl
  have hV := ticks_join hS hT
  have hW := ticks_join hV stop
  refine ⟨_,?_,z,hW⟩
  unfold price
  omega

theorem encoded_startStock_quotient (L R n : ℕ) (hn : n≤L) (t : List Bool) (ht : t.length=W L R)
    (v : Register) :
    let w := W L R
    ∃ k≤7*w+7+n*RecipeReserveTM2.levelMajorant w L+StartStockQuotientTailTM2.price w+1,
      ∃ z, Ticks (TM2.step machine) k (initial (List.replicate n ()) t (bits w R) v)
        ⟨none,z,terminal (List.replicate n ()) t (bits w R) (bits (w+1) (stock n))
          (bits w (R/stock n)) (bits (w+1) (R%stock n)) (List.replicate (w+1) ())⟩ := by
  intro w
  have hf := reserveCode_width 0 n L (by simpa only [Nat.zero_add] using hn)
  rw [reserveCode_val,reserve_zero] at hf
  have hs := hf.trans_le (Nat.pow_le_pow_right (by decide) (stockWidth L R))
  obtain ⟨k,hk,z,hK⟩ := encoded_quotient n R t ht (capWidth L R) hs v
  have hb := RecipeReserveTM2.slice_price_le (W L R) 0 n L (by simpa only [Nat.zero_add] using hn)
  change k≤price w n at hk
  change RecipeReserveTM2.slicePrice w 0 n≤7*w+5+n*RecipeReserveTM2.levelMajorant w L at hb
  refine ⟨k,?_,z,hK⟩
  unfold price at hk
  omega

end Patience.Orders.Query.StartStockQuotientTM2
