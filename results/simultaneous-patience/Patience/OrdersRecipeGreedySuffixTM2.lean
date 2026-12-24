module
public import Patience.OrdersRecipeUnaryTwinTM2
public import Patience.OrdersRecipeReserveTM2

/-! # Original greedy suffix, with physically charged copies and retirement
Both original unary owners survive distinct charged twins; one actual
successor token is placed on the temporary level before the exact reserve
traversal, and all occupied residual level data is then popped. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGreedySuffixTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Wide | oldLevel | level | levelCopy | oldLength | length | lengthCopy
deriving DecidableEq, Repr, Fintype

abbrev Prev := RecipeReserveTM2.Bank
abbrev Bank := Wide ⊕ Prev
set_option synthInstance.maxSize 4096 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Wide ⊕ Prev))
abbrev Alphabet : Bank → Type
  | .inl _ => Unit
  | .inr k => RecipeReserveTM2.Alphabet k
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Register := RecipeReserveTM2.Register

inductive Phase
  | level (q : RecipeUnaryTwinTM2.Phase)
  | length (q : RecipeUnaryTwinTM2.Phase)
  | bump
  | reserve (q : RecipeReserveTM2.Phase)
  | clean (a : Bool)
  | done (a : Bool)

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def twinSlot (a : Bool) : RecipeUnaryTwinTM2.Bank → Bank
  | .src => .inl (if a then .oldLength else .oldLevel)
  | .keep => .inl (if a then .length else .level)
  | .copy => .inl (if a then .lengthCopy else .levelCopy)

def twinLayout (a : Bool) : Layout RecipeUnaryTwinTM2.Alphabet Alphabet :=
  ⟨⟨twinSlot a,by intro k l h; cases a <;> cases k <;> cases l <;> simp_all [twinSlot]⟩,
    fun k => match k with
      | .src | .keep | .copy => by cases a <;> exact Equiv.refl Unit⟩

def home (k : Prev) : Σ j : Bank, RecipeReserveTM2.Alphabet k ≃ Alphabet j :=
  match k with
  | .inl (.inl (.inl (.inl .ell))) => ⟨.inl .levelCopy,Equiv.refl Unit⟩
  | .inr .remaining => ⟨.inl .lengthCopy,Equiv.refl Unit⟩
  | k => ⟨.inr k,Equiv.refl _⟩

def slot (k : Prev) : Bank := (home k).1
def levelKey : Prev := .inl RecipeReserveDescentTM2.levelKey
def templateKey : Prev := .inl RecipeReserveDescentTM2.templateKey

private theorem slot_cases (k : Prev) :
      slot k=if k=levelKey then .inl .levelCopy else if k=.inr .remaining then .inl .lengthCopy else .inr k := by
  cases k with
  | inr k => cases k <;> rfl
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

theorem slots_injective : Injective slot := by
  intro k l e
  rw [slot_cases,slot_cases] at e
  by_cases hk : k=levelKey <;> by_cases hl : l=levelKey <;>
    by_cases hu : k=.inr .remaining <;> by_cases hv : l=.inr .remaining <;>
    simp_all [levelKey,RecipeReserveDescentTM2.levelKey]

def reserveLayout : Layout RecipeReserveTM2.Alphabet Alphabet :=
  ⟨⟨slot,slots_injective⟩,fun k => (home k).2⟩

def machine : Phase → Stmt
  | .level q => relocate (twinLayout false) Phase.level (fun _ => .length .read) (RecipeUnaryTwinTM2.machine q)
  | .length q => relocate (twinLayout true) Phase.length (fun _ => .bump) (RecipeUnaryTwinTM2.machine q)
  | .bump => .push (.inl .levelCopy) (fun _ => ()) (.goto (fun _ => .reserve .ready))
  | .reserve q => relocate reserveLayout Phase.reserve (fun r => .clean (r.getD false)) (RecipeReserveTM2.machine q)
  | .clean a => StackBankDrain.loop (.inl .levelCopy) (.clean a) (.done a)
  | .done a => .load (fun _ => some a) .halt

def owned (j n jj nn j0 n0 : List Unit) (t q : List Bool) (a : Bool) : Stacks
  | .inl .level => j
  | .inl .length => n
  | .inl .levelCopy => jj
  | .inl .lengthCopy => nn
  | .inl .oldLevel => j0
  | .inl .oldLength => n0
  | .inr k => RecipeReserveTM2.frame [] t [] [] [] a q k

def initial (u v : List Unit) (t : List Bool) (r : Register) : Cfg :=
  ⟨some (.level .read),r,owned [] [] [] [] u v t [] false⟩

def price (w j n : ℕ) := 4*(j+n)+11+RecipeReserveTM2.slicePrice w (j+1) n+2

theorem stack_calls (q : Phase) : stackCalls (machine q)≤1 := by
  cases q with
  | level q | length q => rw [machine,relocate_calls];exact RecipeUnaryTwinTM2.stack_calls q
  | bump => exact le_rfl
  | reserve q => rw [machine,relocate_calls];exact RecipeReserveTM2.stack_calls q
  | clean => rw [machine,StackBankDrain.stack_calls]
  | done => exact Nat.zero_le _

private def twinOwner (a : Bool) (s : Stacks) : RecipeUnaryTwinTM2.Bank → List Unit
  | .src => if a then s (.inl .oldLength) else s (.inl .oldLevel)
  | .keep => if a then s (.inl .length) else s (.inl .level)
  | .copy => if a then s (.inl .lengthCopy) else s (.inl .levelCopy)

private theorem twinView (a : Bool) (s : Stacks) (k : RecipeUnaryTwinTM2.Bank) :
    project (twinLayout a) s k=twinOwner a s k := by
  cases a <;> cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

theorem encoded_suffix {w : ℕ} (j n : ℕ) (t : List Bool) (ht : t.length=w)
    (hf : reserve (j+1) n<2^w) (r : Register) :
    ∃ k≤price w j n, ∃ a,
      Ticks (TM2.step machine) k (initial (List.replicate j ()) (List.replicate n ()) t r)
        ⟨none,some a,owned (List.replicate j ()) (List.replicate n ()) [] [] [] [] t
          (bits w (reserve (j+1) n)) a⟩ := by
  let u := List.replicate j ()
  let v := List.replicate n ()
  let out := bits w (reserve (j+1) n)
  let ini := initial u v t r
  obtain ⟨i,hi,z,hI⟩ := RecipeUnaryTwinTM2.encoded_twin j r
  have h0 : Related (twinLayout false) Phase.level (fun _ => .length .read)
      (RecipeUnaryTwinTM2.active (RecipeUnaryTwinMachine.start u) r) ini := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [twinView];cases k <;> rfl
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next (twinLayout false) Phase.level (fun _ => .length .read)
    RecipeUnaryTwinTM2.machine machine (fun _ => rfl) hI h0
  have sFrame : s=owned u [] u [] [] v t [] false := by
    funext k
    cases k with
    | inl k =>
      cases k with
      | oldLevel => have e := congrFun hP RecipeUnaryTwinTM2.Bank.src; rwa [twinView] at e
      | level => have e := congrFun hP RecipeUnaryTwinTM2.Bank.keep; rwa [twinView] at e
      | levelCopy => have e := congrFun hP RecipeUnaryTwinTM2.Bank.copy; rwa [twinView] at e
      | _ => exact hF _ (by intro k;cases k <;> decide)
    | inr k => exact hF _ (by intro k;cases k <;> intro eq <;> cases eq)
  rw [sFrame] at hS
  obtain ⟨l,hl,b,hL⟩ := RecipeUnaryTwinTM2.encoded_twin n z
  have h1 : Related (twinLayout true) Phase.length (fun _ => .bump)
      (RecipeUnaryTwinTM2.active (RecipeUnaryTwinMachine.start v) z)
      (⟨some (.length .read),z,owned u [] u [] [] v t [] false⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [twinView];cases k <;> rfl
  obtain ⟨g,hG,hQ,hJ⟩ := halt_to_next (twinLayout true) Phase.length (fun _ => .bump)
    RecipeUnaryTwinTM2.machine machine (fun _ => rfl) hL h1
  have gFrame : g=owned u v u v [] [] t [] false := by
    funext k
    cases k with
    | inl k =>
      cases k with
      | oldLength => have e := congrFun hQ RecipeUnaryTwinTM2.Bank.src; rwa [twinView] at e
      | length => have e := congrFun hQ RecipeUnaryTwinTM2.Bank.keep; rwa [twinView] at e
      | lengthCopy => have e := congrFun hQ RecipeUnaryTwinTM2.Bank.copy; rwa [twinView] at e
      | _ => exact hJ _ (by intro k;cases k <;> decide)
    | inr k => exact hJ _ (by intro k;cases k <;> intro eq <;> cases eq)
  rw [gFrame] at hG
  have bump : Ticks (TM2.step machine) 1 ⟨some .bump,b,owned u v u v [] [] t [] false⟩
      ⟨some (.reserve .ready),b,owned u v (()::u) v [] [] t [] false⟩ := by
    apply ticks_one
    simp only [TM2.step,machine,TM2.stepAux,Option.some.injEq]
    congr 1;funext k
    cases k with | inl k => cases k <;> rfl | inr k => rfl
  have h2 : Related reserveLayout Phase.reserve (fun r => .clean (r.getD false))
      (RecipeReserveTM2.initial (j+1) n t b)
      (⟨some (.reserve .ready),b,owned u v (()::u) v [] [] t [] false⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | inr k => cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
    | inl k =>
      cases k with
      | inl k =>
        cases k with
        | inl k =>
          cases k with
          | inl k => cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
          | inr k =>
            cases k with
            | inl k => cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
            | inr k => cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
        | inr k => cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
      | inr k => cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
  obtain ⟨k,hk,a,hK⟩ := RecipeReserveTM2.encoded_reserve t ht (j+1) n b hf
  obtain ⟨f,hT,hR,hN⟩ := halt_to_next reserveLayout Phase.reserve (fun r => .clean (r.getD false))
    RecipeReserveTM2.machine machine (fun _ => rfl) hK h2
  let old := List.replicate (j+1+n) ()
  have hEnd : f=owned u v old [] [] [] t out a := by
    funext k
    cases k with
    | inl k =>
      cases k with
      | levelCopy =>
        have e := congrFun hR levelKey
        change List.map id (f (.inl .levelCopy))=old at e
        rwa [List.map_id_fun] at e
      | lengthCopy =>
        have e := congrFun hR (Sum.inr RecipeReserveTM2.Work.remaining)
        change List.map id (f (.inl .lengthCopy))=[] at e
        rwa [List.map_id_fun] at e
      | _ =>
        exact hN _ (by
          intro l
          rw [show reserveLayout.slot l=slot l from rfl,slot_cases]
          split <;> first | decide | (split <;> first | decide | (intro en;cases en)))
    | inr k =>
      have e := congrFun hR k
      cases k with
      | inr k =>
        cases k with
        | remaining =>
          exact hN _ (by
            intro l
            rw [show reserveLayout.slot l=slot l from rfl,slot_cases]
            split
            · decide
            · split
              · decide
              · rename_i he
                exact fun eq => he (Sum.inr_injective eq).symm)
        | _ => change List.map id _=_ at e; rw [List.map_id_fun] at e;exact e
      | inl k =>
        cases k with
        | inl k =>
          cases k with
          | inl k =>
            cases k with
            | inl k =>
              cases k with
              | ell =>
                exact hN _ (by
                  intro l
                  rw [show reserveLayout.slot l=slot l from rfl,slot_cases]
                  split
                  · decide
                  · rename_i he
                    split
                    · decide
                    · exact fun eq => he (Sum.inr_injective eq).symm)
              | _ => change List.map id _=_ at e; rw [List.map_id_fun] at e;exact e
            | inr k =>
              cases k with
              | inl k => cases k <;> (change List.map id _=_ at e;rw [List.map_id_fun] at e;exact e)
              | inr k => cases k <;> (change List.map id _=_ at e;rw [List.map_id_fun] at e;exact e)
          | inr k => cases k <;> (change List.map id _=_ at e;rw [List.map_id_fun] at e;exact e)
        | inr k => cases k <;> (change List.map id _=_ at e;rw [List.map_id_fun] at e;exact e)
  rw [hEnd] at hT
  have cleanup : Ticks (TM2.step machine) (j+1+n+1)
      ⟨some (.clean a),some a,owned u v old [] [] [] t out a⟩
      ⟨some (.done a),none,owned u v [] [] [] [] t out a⟩ := by
    have e := StackBankDrain.full_frame machine (.inl .levelCopy) (.clean a) (.done a) rfl
      (s := owned u v old [] [] [] t out a) (f := owned u v [] [] [] [] t out a) (some a) rfl
      (by intro j hne;cases j with
          | inl k => cases k <;> first | rfl | exact False.elim (hne rfl)
          | inr k => rfl)
    simpa only [owned,old,List.length_replicate] using e
  have stop : Ticks (TM2.step machine) 1 ⟨some (.done a),none,owned u v [] [] [] [] t out a⟩
      ⟨none,some a,owned u v [] [] [] [] t out a⟩ := ticks_one rfl
  have hA := ticks_join hS hG
  have hB := ticks_join hA bump
  have hC := ticks_join hB hT
  have hD := ticks_join hC cleanup
  refine ⟨_,?_,a,ticks_join hD stop⟩
  unfold price
  omega

end Patience.Orders.Query.RecipeGreedySuffixTM2
