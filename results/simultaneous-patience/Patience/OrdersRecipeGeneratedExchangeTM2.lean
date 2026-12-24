module
public import Patience.OrdersRecipeReserveBaseTM2
public import Patience.OrdersRecipeRaisedFactorTM2
public import Patience.OrdersRecipeExchangeArithmeticTM2
public import Patience.OrdersRecipeGeneratedExchange

/-! # Actual source exchange generation before physical retirement

Generate both stock factors from the same physical level and template,
then run the real finite powers and multiply. Layouts transfer the
physical owners in place, preserving the exact source residuals. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGeneratedExchangeTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Base := RecipeReserveBaseTM2.Bank
abbrev Raised := RecipeRaisedFactorTM2.Bank
abbrev Exchange := RecipeExchangeArithmeticTM2.Bank
abbrev Bank := Base ⊕ (Raised ⊕ Exchange)

set_option synthInstance.maxSize 8192 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Base ⊕ (Raised ⊕ Exchange)))
abbrev Alphabet : Bank → Type
  | .inl k => RecipeReserveBaseTM2.Alphabet k
  | .inr (.inl k) => RecipeRaisedFactorTM2.Alphabet k
  | .inr (.inr k) => RecipeExchangeArithmeticTM2.Alphabet k
abbrev Stacks := ∀ k : Bank, List (Alphabet k)
abbrev Register := RecipeExchangeArithmeticTM2.Register
abbrev bKey (k : Base) : Bank := .inl k
abbrev rKey (k : Raised) : Bank := .inr (.inl k)
abbrev eKey (k : Exchange) : Bank := .inr (.inr k)
abbrev bLevel : Base := .inl (.inl .ell)
abbrev rLevel : Raised := .inl (.inl .ell)
abbrev bTemplate : Base := .inl (.inr (.inl .src))
abbrev rTemplate : Raised := .inl (.inr (.inl .src))
abbrev bFactor : Base := .inr (.inr .out)
abbrev rFactor : Raised := .inr (.inr .out)
abbrev exLeft : Exchange := .inl (.inl .base)
abbrev exRight : Exchange := .inr (.inl (.inl .base))

inductive Phase
  | base (e : Fin 13) (q : RecipeReserveBaseTM2.Phase)
  | raised (e : Fin 13) (a : Bool) (q : RecipeRaisedFactorTM2.Phase)
  | exchange (e : Fin 13) (a b : Bool) (q : RecipeExchangeArithmeticTM2.Phase)
  | parked (e : Fin 13) (a b : Bool)

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def baseLayout : Layout RecipeReserveBaseTM2.Alphabet Alphabet :=
  ⟨⟨bKey,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def raisedHome (k : Raised) : Σ j : Bank, RecipeRaisedFactorTM2.Alphabet k ≃ Alphabet j :=
  match k with
  | .inl (.inl .ell) => ⟨bKey bLevel,Equiv.refl Unit⟩
  | .inl (.inr (.inl .src)) => ⟨bKey bTemplate,Equiv.refl Bool⟩
  | k => ⟨rKey k,Equiv.refl _⟩

def raisedSlot (k : Raised) : Bank := (raisedHome k).1

def exchangeHome (k : Exchange) : Σ j : Bank, RecipeExchangeArithmeticTM2.Alphabet k ≃ Alphabet j :=
  match k with
  | .inl (.inl .base) => ⟨bKey bFactor,Equiv.refl Bool⟩
  | .inr (.inl (.inl .base)) => ⟨rKey rFactor,Equiv.refl Bool⟩
  | k => ⟨eKey k,Equiv.refl _⟩

def exchangeSlot (k : Exchange) : Bank := (exchangeHome k).1

theorem raisedOther (k : Raised) (h₁ : k≠rLevel) (h₂ : k≠rTemplate) :
    raisedSlot k=rKey k ∧ (∀ s : Stacks, List.map (raisedHome k).2.symm (s (raisedSlot k))=s (rKey k)) := by
  rcases k with ((j|(j|j))|(j|j))
  · cases j <;> first | exact False.elim (h₁ rfl) | exact ⟨rfl,fun _ => List.map_id _⟩
  · cases j <;> first | exact False.elim (h₂ rfl) | exact ⟨rfl,fun _ => List.map_id _⟩
  · exact ⟨rfl,fun _ => List.map_id _⟩
  · exact ⟨rfl,fun _ => List.map_id _⟩
  · exact ⟨rfl,fun _ => List.map_id _⟩

theorem exchangeOther (k : Exchange) (h₁ : k≠exLeft) (h₂ : k≠exRight) :
    exchangeSlot k=eKey k ∧
      (∀ s : Stacks, List.map (exchangeHome k).2.symm (s (exchangeSlot k))=s (eKey k)) := by
  rcases k with ((j|j)|((j|j)|j))
  · cases j <;> first | exact False.elim (h₁ rfl) | exact ⟨rfl,fun _ => List.map_id _⟩
  · exact ⟨rfl,fun _ => List.map_id _⟩
  · cases j <;> first | exact False.elim (h₂ rfl) | exact ⟨rfl,fun _ => List.map_id _⟩
  · exact ⟨rfl,fun _ => List.map_id _⟩
  · exact ⟨rfl,fun _ => List.map_id _⟩

theorem raisedSlot_injective : Function.Injective raisedSlot := by
  intro k l h
  by_cases hkl : k=rLevel
  · subst k
    by_cases hl : l=rLevel
    · exact hl.symm
    by_cases ht : l=rTemplate
    · subst l; cases h
    rw [(raisedOther l hl ht).1] at h
    cases h
  by_cases hkt : k=rTemplate
  · subst k
    by_cases hl : l=rLevel
    · subst l; cases h
    by_cases ht : l=rTemplate
    · exact ht.symm
    rw [(raisedOther l hl ht).1] at h
    cases h
  rw [(raisedOther k hkl hkt).1] at h
  by_cases hl : l=rLevel
  · subst l; cases h
  by_cases ht : l=rTemplate
  · subst l; cases h
  rw [(raisedOther l hl ht).1] at h
  exact Sum.inl_injective (Sum.inr_injective h)

theorem exchangeSlot_injective : Function.Injective exchangeSlot := by
  intro k l h
  by_cases hkl : k=exLeft
  · subst k
    by_cases hl : l=exLeft
    · exact hl.symm
    by_cases ht : l=exRight
    · subst l; cases h
    rw [(exchangeOther l hl ht).1] at h
    cases h
  by_cases hkt : k=exRight
  · subst k
    by_cases hl : l=exLeft
    · subst l; cases h
    by_cases ht : l=exRight
    · exact ht.symm
    rw [(exchangeOther l hl ht).1] at h
    cases h
  rw [(exchangeOther k hkl hkt).1] at h
  by_cases hl : l=exLeft
  · subst l; cases h
  by_cases ht : l=exRight
  · subst l; cases h
  rw [(exchangeOther l hl ht).1] at h
  exact Sum.inr_injective (Sum.inr_injective h)

def raisedLayout : Layout RecipeRaisedFactorTM2.Alphabet Alphabet :=
  ⟨⟨raisedSlot,raisedSlot_injective⟩,fun k => (raisedHome k).2⟩

def exchangeLayout : Layout RecipeExchangeArithmeticTM2.Alphabet Alphabet :=
  ⟨⟨exchangeSlot,exchangeSlot_injective⟩,fun k => (exchangeHome k).2⟩

def machine : Phase → Stmt
  | .base e q => relocate baseLayout (Phase.base e) (fun r => .raised e (r.getD false) (.pref (.seed false)))
      (RecipeReserveBaseTM2.machine q)
  | .raised e a q => relocate raisedLayout (Phase.raised e a)
      (fun r => .exchange e a (r.getD false) (.left e (.seed (RecipeExchangeArithmetic.complement e))))
      (RecipeRaisedFactorTM2.machine q)
  | .exchange e a b q => relocate exchangeLayout (Phase.exchange e a b) (fun _ => .parked e a b)
      (RecipeExchangeArithmeticTM2.machine q)
  | .parked _ _ _ => .halt

def owned (a : RecipeReserveBaseTM2.Stacks) (b : RecipeRaisedFactorTM2.Stacks)
    (e : RecipeExchangeArithmeticTM2.Stacks) : Stacks
  | .inl k => a k
  | .inr (.inl k) => b k
  | .inr (.inr k) => e k

def initial (e : Fin 13) (j : List Unit) (t : List Bool) (v : Register) : Cfg :=
  ⟨some (.base e (.pref (.seed false))),v,owned (RecipeReserveBaseTM2.initial j t v).stk
    (fun _ => []) (fun _ => [])⟩

def baseFrame (j w : ℕ) (t : List Bool) (a : Bool) : RecipeReserveBaseTM2.Stacks :=
  let p := 3^(2*j+3)
  RecipeReserveBaseTM2.finished (List.replicate j ()) t (bits w 3) (bits w p) (bits w 1)
    (bits w (p+1)) (bits w 4) (bits w (baseFactor j)) a

def raisedFrame (j w : ℕ) (b : Bool) : RecipeRaisedFactorTM2.Stacks :=
  let p := 3^(2*j+1)
  RecipeRaisedFactorTM2.finished [] [] (bits w 3) (bits w p) (bits w 1)
    (bits w (p+1)) (bits w 36) (bits w (raisedFactor j)) b

def exchangeFrame (j w : ℕ) (e : Fin 13) : RecipeExchangeArithmeticTM2.Stacks :=
  let x := bits w (baseFactor j^(12-e.val))
  let y := bits w (raisedFactor j^e.val)
  let out := bits w (exchangeCode j e.val).val
  RecipeExchangeArithmeticTM2.owned
    (RecipePowerTM2.stackWords (RecipePowerLoopTM2.outputSide (12-e.val) false) [] [] x)
    (RecipePowerTM2.stackWords (RecipePowerLoopTM2.outputSide e.val false) [] [] y) out

def price (j w : ℕ) (e : Fin 13) :=
  RecipeReserveBaseTM2.price j w+RecipeRaisedFactorTM2.price j w+
    RecipeExchangeArithmeticTM2.price w e

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | base e q => rw [machine,relocate_calls]; exact RecipeReserveBaseTM2.stack_calls q
  | raised e a q => rw [machine,relocate_calls]; exact RecipeRaisedFactorTM2.stack_calls q
  | exchange e a b q => rw [machine,relocate_calls]; exact RecipeExchangeArithmeticTM2.stack_calls q
  | parked => exact Nat.zero_le _

private theorem baseView (s : Stacks) (k : Base) : project baseLayout s k=s (bKey k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem roundFrame (j : Raised) (h₁ : j≠rLevel) (h₂ : j≠rTemplate)
    (l : List Unit) (t three p one a m out : List Bool) (side : Bool) :
    RecipeRaisedFactorTM2.finished l t three p one a m out side j=
      RecipeRaisedFactorTM2.finished [] [] three p one a m out side j := by
  rcases j with ((k|(k|k))|k)
  · cases k <;> first | exact False.elim (h₁ rfl) | rfl
  · cases k <;> first | exact False.elim (h₂ rfl) | rfl
  · rcases k with (k|k) <;> cases k <;> rfl
  · cases k <;> rfl

private theorem powerFrame (j : Exchange) (h₁ : j≠exLeft) (h₂ : j≠exRight)
    (e : Fin 13) (A B x y out : List Bool) :
    RecipeExchangeArithmeticTM2.owned
      (RecipePowerTM2.stackWords (RecipePowerLoopTM2.outputSide (12-e.val) false) [] A x)
      (RecipePowerTM2.stackWords (RecipePowerLoopTM2.outputSide e.val false) [] B y) out j=
    RecipeExchangeArithmeticTM2.owned
      (RecipePowerTM2.stackWords (RecipePowerLoopTM2.outputSide (12-e.val) false) [] [] x)
      (RecipePowerTM2.stackWords (RecipePowerLoopTM2.outputSide e.val false) [] [] y) out j := by
  rcases j with ((k|k)|((k|k)|k))
  · cases k <;> first | exact False.elim (h₁ rfl) | rfl
  · rfl
  · cases k <;> first | exact False.elim (h₂ rfl) | rfl
  · rfl
  · rcases k with (k|k) <;> cases k <;> rfl

theorem encoded_parked {w j : ℕ} (t : List Bool) (ht : t.length=w) (e : Fin 13)
    (ha : baseFactor j<2^w) (hb : raisedFactor j<2^w) (hf : (exchangeCode j e.val).val<2^w)
    (v : Register) :
    ∃ n≤price j w e, ∃ a b z,
      Ticks (TM2.step machine) n (initial e (List.replicate j ()) t v)
        ⟨some (.parked e a b),z,owned (baseFrame j w t a) (raisedFrame j w b) (exchangeFrame j w e)⟩ := by
  let u := List.replicate j ()
  let A := bits w (baseFactor j)
  let B := bits w (raisedFactor j)
  obtain ⟨i,hi,a,I⟩ := RecipeReserveBaseTM2.encoded_base t ht ha v
  have R0 : Related baseLayout (Phase.base e) (fun r => .raised e (r.getD false) (.pref (.seed false)))
      (RecipeReserveBaseTM2.initial u t v) (initial e u t v) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [baseView];rfl
  obtain ⟨f,F,FP,FF⟩ := halt_to_next baseLayout (Phase.base e)
    (fun r => .raised e (r.getD false) (.pref (.seed false)))
    RecipeReserveBaseTM2.machine machine (fun _ => rfl) I R0
  have fBase (k : Base) : f (bKey k)=baseFrame j w t a k := by
    have q := congrFun FP k
    rwa [baseView] at q
  have fRaised (k : Raised) : f (rKey k)=[] := FF _ (by intro j eq;cases eq)
  have fExchange (k : Exchange) : f (eKey k)=[] := FF _ (by intro j eq;cases eq)
  obtain ⟨l,hl,b,L⟩ := RecipeRaisedFactorTM2.encoded_raised t ht hb (some a)
  have R1 : Related raisedLayout (Phase.raised e a)
      (fun r => .exchange e a (r.getD false) (.left e (.seed (RecipeExchangeArithmetic.complement e))))
      (RecipeRaisedFactorTM2.initial u t (some a)) (⟨some (.raised e a (.pref (.seed false))),some a,f⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    by_cases h₁ : k=rLevel
    · subst k
      change List.map id (f (bKey bLevel))=u
      rw [List.map_id_fun,fBase];rfl
    by_cases h₂ : k=rTemplate
    · subst k
      change List.map id (f (bKey bTemplate))=t
      rw [List.map_id_fun,fBase];rfl
    change List.map (raisedHome k).2.symm (f (raisedSlot k))=_
    rw [(raisedOther k h₁ h₂).2,fRaised]
    rcases k with ((k|(k|k))|k)
    · cases k <;> first | exact False.elim (h₁ rfl) | rfl
    · cases k <;> first | exact False.elim (h₂ rfl) | rfl
    · rfl
    · rfl
  obtain ⟨g,G,GP,GF⟩ := halt_to_next raisedLayout (Phase.raised e a)
    (fun r => .exchange e a (r.getD false) (.left e (.seed (RecipeExchangeArithmetic.complement e))))
    RecipeRaisedFactorTM2.machine machine (fun _ => rfl) L R1
  have gBase (k : Base) : g (bKey k)=baseFrame j w t a k := by
    by_cases h₁ : k=bLevel
    · subst k
      have q := congrFun GP rLevel
      change List.map id (g (bKey bLevel))=u at q
      rw [List.map_id_fun] at q
      exact q
    by_cases h₂ : k=bTemplate
    · subst k
      have q := congrFun GP rTemplate
      change List.map id (g (bKey bTemplate))=t at q
      rw [List.map_id_fun] at q
      exact q
    refine (GF _ ?_).trans (fBase k)
    intro l eq
    by_cases h₃ : l=rLevel
    · subst l; exact h₁ (Sum.inl_injective eq)
    by_cases h₄ : l=rTemplate
    · subst l; exact h₂ (Sum.inl_injective eq)
    change bKey k=raisedSlot l at eq
    rw [(raisedOther l h₃ h₄).1] at eq
    cases eq
  have gRaised (k : Raised) : g (rKey k)=raisedFrame j w b k := by
    by_cases h₁ : k=rLevel
    · subst k
      refine (GF _ ?_).trans (fRaised _)
      intro j eq
      by_cases h₃ : j=rLevel
      · subst j; cases eq
      by_cases h₄ : j=rTemplate
      · subst j; cases eq
      change rKey rLevel=raisedSlot j at eq
      rw [(raisedOther j h₃ h₄).1] at eq
      exact h₃ ((Sum.inl_injective (Sum.inr_injective eq)).symm)
    by_cases h₂ : k=rTemplate
    · subst k
      refine (GF _ ?_).trans (fRaised _)
      intro j eq
      by_cases h₃ : j=rLevel
      · subst j; cases eq
      by_cases h₄ : j=rTemplate
      · subst j; cases eq
      change rKey rTemplate=raisedSlot j at eq
      rw [(raisedOther j h₃ h₄).1] at eq
      exact h₄ ((Sum.inl_injective (Sum.inr_injective eq)).symm)
    have q := congrFun GP k
    change List.map (raisedHome k).2.symm (g (raisedSlot k))=_ at q
    rw [(raisedOther k h₁ h₂).2] at q
    exact q.trans (roundFrame k h₁ h₂ _ _ _ _ _ _ _ _ _)
  have gExchange (k : Exchange) : g (eKey k)=[] := by
    refine (GF _ ?_).trans (fExchange k)
    intro l eq
    by_cases h₁ : l=rLevel
    · subst l; cases eq
    by_cases h₂ : l=rTemplate
    · subst l; cases eq
    change eKey k=raisedSlot l at eq
    rw [(raisedOther l h₁ h₂).1] at eq
    cases eq
  have ha₀ : 0<baseFactor j := by unfold baseFactor; positivity
  have hb₀ : 0<raisedFactor j := by unfold raisedFactor; positivity
  obtain ⟨k,hk,z,K⟩ := RecipeExchangeArithmeticTM2.encoded_exchange e ha hb ha₀ hb₀ hf (some b)
  have R2 : Related exchangeLayout (Phase.exchange e a b) (fun _ => .parked e a b)
      (RecipeExchangeArithmeticTM2.initial e A B (some b))
      (⟨some (.exchange e a b (.left e (.seed (RecipeExchangeArithmetic.complement e)))),some b,g⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext l
    by_cases h₁ : l=exLeft
    · subst l
      change List.map id (g (bKey bFactor))=A
      rw [List.map_id_fun,gBase];rfl
    by_cases h₂ : l=exRight
    · subst l
      change List.map id (g (rKey rFactor))=B
      rw [List.map_id_fun,gRaised];rfl
    change List.map (exchangeHome l).2.symm (g (exchangeSlot l))=_
    rw [(exchangeOther l h₁ h₂).2,gExchange]
    rcases l with ((l|l)|((l|l)|l))
    · cases l <;> first | exact False.elim (h₁ rfl) | rfl
    · rfl
    · cases l <;> first | exact False.elim (h₂ rfl) | rfl
    · rfl
    · cases l with
      | inl => rfl
      | inr l => cases l <;> rfl
  obtain ⟨q,Q,QP,QF⟩ := halt_to_next exchangeLayout (Phase.exchange e a b) (fun _ => .parked e a b)
    RecipeExchangeArithmeticTM2.machine machine (fun _ => rfl) K R2
  have hFrame : q=owned (baseFrame j w t a) (raisedFrame j w b) (exchangeFrame j w e) := by
    funext l
    rcases l with (l|(l|l))
    · by_cases h₁ : l=bFactor
      · subst l
        have p := congrFun QP exLeft
        change List.map id (q (bKey bFactor))=A at p
        rwa [List.map_id_fun] at p
      · refine (QF _ ?_).trans (gBase l)
        intro k eq
        by_cases h₃ : k=exLeft
        · subst k; exact h₁ (Sum.inl_injective eq)
        by_cases h₄ : k=exRight
        · subst k; cases eq
        change bKey l=exchangeSlot k at eq
        rw [(exchangeOther k h₃ h₄).1] at eq
        cases eq
    · by_cases h₁ : l=rFactor
      · subst l
        have p := congrFun QP exRight
        change List.map id (q (rKey rFactor))=B at p
        rwa [List.map_id_fun] at p
      · refine (QF _ ?_).trans (gRaised l)
        intro k eq
        by_cases h₃ : k=exLeft
        · subst k; cases eq
        by_cases h₄ : k=exRight
        · subst k; exact h₁ (Sum.inl_injective (Sum.inr_injective eq))
        change rKey l=exchangeSlot k at eq
        rw [(exchangeOther k h₃ h₄).1] at eq
        cases eq
    · by_cases h₁ : l=exLeft
      · subst l
        refine (QF _ ?_).trans (gExchange _)
        intro k eq
        by_cases h₃ : k=exLeft
        · subst k; cases eq
        by_cases h₄ : k=exRight
        · subst k; cases eq
        change eKey exLeft=exchangeSlot k at eq
        rw [(exchangeOther k h₃ h₄).1] at eq
        exact h₃ ((Sum.inr_injective (Sum.inr_injective eq)).symm)
      by_cases h₂ : l=exRight
      · subst l
        refine (QF _ ?_).trans (gExchange _)
        intro k eq
        by_cases h₃ : k=exLeft
        · subst k; cases eq
        by_cases h₄ : k=exRight
        · subst k; cases eq
        change eKey exRight=exchangeSlot k at eq
        rw [(exchangeOther k h₃ h₄).1] at eq
        exact h₄ ((Sum.inr_injective (Sum.inr_injective eq)).symm)
      have p := congrFun QP l
      change List.map (exchangeHome l).2.symm (q (exchangeSlot l))=_ at p
      rw [(exchangeOther l h₁ h₂).2] at p
      exact p.trans (powerFrame l h₁ h₂ e _ _ _ _ _)
  rw [hFrame] at Q
  refine ⟨i+l+k,?_,a,b,z,ticks_join (ticks_join F G) Q⟩
  unfold price
  omega

end Patience.Orders.Query.RecipeGeneratedExchangeTM2
