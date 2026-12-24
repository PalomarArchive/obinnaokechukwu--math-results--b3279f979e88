module
public import Patience.OrdersRecipeGreedySuffixTM2
public import Patience.OrdersRecipeGreedyDigitTM2
public import Patience.OrdersStackActiveRelocate
public import Patience.OrdersRecipeGreedyLayerMachine

/-! # Exact first half of the source greedy layer

Generate the true reserve suffix, then perform the checked descending
digit search. Layouts pass suffix product, level and template
without copying; the remaining-layer word is physically framed. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeLayerSelectTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join)
open CountedStackCompiler (stackCalls)
abbrev Suffix := RecipeGreedySuffixTM2.Bank
abbrev Digit := RecipeGreedyDigitTM2.Bank
inductive Carry | cap | prefixWord deriving DecidableEq, Fintype
abbrev Bank := Suffix ⊕ (Digit ⊕ Carry)

set_option synthInstance.maxSize 8192 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Suffix ⊕ (Digit ⊕ Carry)))

abbrev Alphabet : Bank → Type
  | .inl k => RecipeGreedySuffixTM2.Alphabet k
  | .inr (.inl k) => RecipeGreedyDigitTM2.Alphabet k
  | .inr (.inr _) => Bool
abbrev Register := RecipeGreedyDigitTM2.Register
abbrev Stacks := ∀ k : Bank, List (Alphabet k)
inductive Phase
  | suffix (q : RecipeGreedySuffixTM2.Phase)
  | digit (a : Bool) (q : RecipeGreedyDigitTM2.Phase)
  | done
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

abbrev sLevel : Bank := .inl (.inl .level)
abbrev sRemaining : Bank := .inl (.inl .length)
abbrev sTemplate : Bank := .inl (.inr RecipeGreedySuffixTM2.templateKey)
abbrev sCap : Bank := .inr (.inr .cap)
abbrev sPrefix : Bank := .inr (.inr .prefixWord)
abbrev sReserve (a : Bool) : Bank := if a then .inl (.inr (.inr .a1)) else .inl (.inr (.inr .a0))

abbrev dLevel : Digit := .inl (RecipeGeneratedExchangeTM2.bKey RecipeGeneratedExchangeTM2.bLevel)
abbrev dTemplate : Digit := .inl (RecipeGeneratedExchangeTM2.bKey RecipeGeneratedExchangeTM2.bTemplate)
abbrev dCap : Digit := .inr .cap
abbrev dPrefix : Digit := .inr .prefixWord
abbrev dReserve : Digit := .inr .reserve

def suffixLayout : Layout RecipeGreedySuffixTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def digitHome (a : Bool) (k : Digit) : Σ j : Bank, RecipeGreedyDigitTM2.Alphabet k ≃ Alphabet j :=
  if h : k=dLevel then ⟨sLevel,by subst k;exact Equiv.refl Unit⟩
  else if h : k=dTemplate then ⟨sTemplate,by subst k;exact Equiv.refl Bool⟩
  else if h : k=dCap then ⟨sCap,by subst k;exact Equiv.refl Bool⟩
  else if h : k=dPrefix then ⟨sPrefix,by subst k;exact Equiv.refl Bool⟩
  else if h : k=dReserve then ⟨sReserve a,by subst k;cases a <;> exact Equiv.refl Bool⟩
  else ⟨.inr (.inl k),Equiv.refl _⟩

def digitSlot (a : Bool) (k : Digit) : Bank := (digitHome a k).1

theorem digitSlot_cases (a : Bool) (k : Digit) : digitSlot a k=
    if k=dLevel then sLevel else if k=dTemplate then sTemplate else if k=dCap then sCap
    else if k=dPrefix then sPrefix else if k=dReserve then sReserve a else .inr (.inl k) := by
  unfold digitSlot digitHome
  split_ifs <;> rfl

theorem digitSlot_injective (a : Bool) : Function.Injective (digitSlot a) := by
  intro k l h
  rw [digitSlot_cases,digitSlot_cases] at h
  split_ifs at h <;> cases a <;> simp_all [sReserve,sTemplate,RecipeGreedySuffixTM2.templateKey,
    RecipeReserveDescentTM2.templateKey]

def digitLayout (a : Bool) : Layout RecipeGreedyDigitTM2.Alphabet Alphabet :=
  ⟨⟨digitSlot a,digitSlot_injective a⟩,fun k => (digitHome a k).2⟩

def machine : Phase → Stmt
  | .suffix q => relocate suffixLayout Phase.suffix (fun r => .digit (r.getD false) (.ready 12))
      (RecipeGreedySuffixTM2.machine q)
  | .digit _ (.selected _) => .halt
  | .digit a q => relocate (digitLayout a) (Phase.digit a) (fun _ => .done) (RecipeGreedyDigitTM2.machine q)
  | .done => .halt

def owned (f : RecipeGreedySuffixTM2.Stacks) (R C : List Bool) : Stacks
  | .inl k => f k
  | .inr (.inl _) => []
  | .inr (.inr .cap) => R
  | .inr (.inr .prefixWord) => C

def initial (j n : List Unit) (t R C : List Bool) (v : Register) : Cfg :=
  ⟨some (.suffix (.level .read)),v,owned (RecipeGreedySuffixTM2.initial j n t v).stk R C⟩

def prepared (j n : List Unit) (t R C z : List Bool) (a : Bool) : Stacks :=
  owned (RecipeGreedySuffixTM2.owned j n [] [] [] [] t z a) R C

def price (w j n : ℕ) := RecipeGreedySuffixTM2.price w j n+RecipeGreedyDigitTM2.price j w 12

theorem stack_calls (q : Phase) : stackCalls (machine q)≤1 := by
  cases q with
  | suffix q => rw [machine,relocate_calls]; exact RecipeGreedySuffixTM2.stack_calls q
  | digit a q =>
    cases q <;> first | exact Nat.zero_le _ |
      (simp only [machine,relocate_calls]; exact RecipeGreedyDigitTM2.stack_calls _)
  | done => exact Nat.zero_le _

private theorem sufView (s : Stacks) (k : Suffix) : project suffixLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem digit_no_slots (j : Digit) (a : Bool)
    (h₁ : j≠dLevel) (h₂ : j≠dTemplate) (h₃ : j≠dCap) (h₄ : j≠dPrefix) (h₅ : j≠dReserve)
    (s : Stacks) : project (digitLayout a) s j=s (.inr (.inl j)) := by
  change List.map (digitHome a j).2.symm (s (digitHome a j).1)=s (.inr (.inl j))
  unfold digitHome
  rw [dite_eq_right h₁,dite_eq_right h₂,dite_eq_right h₃,dite_eq_right h₄,dite_eq_right h₅]
  exact List.map_id _

theorem project_prepared (j n : List Unit) (t R C z : List Bool) (a : Bool) :
    project (digitLayout a) (prepared j n t R C z a)=RecipeGeneratedTrialTM2.finished j t R C z := by
  funext k
  by_cases h₁ : k=dLevel
  · subst k
    change List.map id j=j
    exact List.map_id _
  by_cases h₂ : k=dTemplate
  · subst k
    change List.map id t=t
    exact List.map_id _
  by_cases h₃ : k=dCap
  · subst k
    change List.map id R=R
    exact List.map_id _
  by_cases h₄ : k=dPrefix
  · subst k
    change List.map id C=C
    exact List.map_id _
  by_cases h₅ : k=dReserve
  · subst k
    cases a <;> (change List.map id z=z; exact List.map_id _)
  rw [digit_no_slots _ _ h₁ h₂ h₃ h₄ h₅]
  rcases k with ((((k|(k|(k|k)))|(k|k))|(((k|(k|(k|k)))|(k|k))|((k|k)|((k|k)|(k|k)))))|k)
  all_goals cases k <;> first
    | exact False.elim (h₁ rfl) | exact False.elim (h₂ rfl)
    | exact False.elim (h₃ rfl) | exact False.elim (h₄ rfl) | exact False.elim (h₅ rfl) | rfl

theorem encoded_select (L R c j n : ℕ) (t : List Bool) (ht : t.length=W L R)
    (hc : 0<c) (hL : j+1+n≤L) (h : c*reserve j (n+1)≤R) (v : Register) :
    let w := W L R
    let z := reserve (j+1) n
    ∃ k≤price w j n, ∃ (a : Bool) (m : Fin 13) (r : Register),
      Ticks (TM2.step machine) k (initial (List.replicate j ()) (List.replicate n ())
        t (bits w R) (bits w c) v)
        ⟨some (.digit a (.selected m)),r,prepared (List.replicate j ()) (List.replicate n ())
          t (bits w R) (bits w c) (bits w z) a⟩ ∧ m.val=pick R c j z := by
  intro w z
  let J := List.replicate j ()
  let N := List.replicate n ()
  let R' := bits w R
  let C := bits w c
  let Z := bits w z
  have hbase : c*baseFactor j^12*z≤R :=
    by simpa only [reserve_succ,Nat.mul_assoc,z] using h
  have hz : 0<z := reserve_pos (j+1) n
  have hzf : z<2^w := by
    have hh := (reserveCode_width (j+1) n L hL).trans_le (Nat.pow_le_pow_right (by decide) (stockWidth L R))
    rwa [reserveCode_val] at hh
  obtain ⟨i,hi,a,I⟩ := RecipeGreedySuffixTM2.encoded_suffix j n t ht hzf v
  have H0 : Related suffixLayout Phase.suffix (fun r => .digit (r.getD false) (.ready 12))
      (RecipeGreedySuffixTM2.initial J N t v) (initial J N t R' C v) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [sufView];rfl
  obtain ⟨s,S,SP,SF⟩ := halt_to_next suffixLayout Phase.suffix (fun r => .digit (r.getD false) (.ready 12))
    RecipeGreedySuffixTM2.machine machine (fun _ => rfl) I H0
  let f := prepared J N t R' C Z a
  have hS : s=f := by
    funext k
    rcases k with (k|k)
    · have e := congrFun SP k
      rwa [sufView] at e
    · cases k with
      | inl => exact SF _ (by intro j eq;cases eq)
      | inr k => cases k <;> exact SF _ (by intro j eq;cases eq)
  rw [hS] at S
  obtain ⟨l,hl,m,r,D,hD⟩ := RecipeGreedyDigitTM2.encoded_digit L R c j z t ht hc hz (by omega) hbase (some a)
  have H1 : Related (digitLayout a) (Phase.digit a) (fun _ => .done)
      (RecipeGreedyDigitTM2.initial 12 J t R' C Z (some a))
      (⟨some (.digit a (.ready 12)),some a,f⟩ : Cfg) :=
    ⟨rfl,rfl,project_prepared J N t R' C Z a⟩
  obtain ⟨p,P,PP,PF⟩ := StackActiveRelocate.active_to_next (digitLayout a) (Phase.digit a) (fun _ => .done)
    RecipeGreedyDigitTM2.machine machine (by intro q v s h;cases q <;> first | rfl | cases h) D H1
  have hP : p=f := StackActiveRelocate.frame_eq (digitLayout a) p f
    (PP.trans (project_prepared J N t R' C Z a).symm) PF
  rw [hP] at P
  change i≤RecipeGreedySuffixTM2.price w j n at hi
  change l≤RecipeGreedyDigitTM2.price j w 12 at hl
  exact ⟨_,by unfold price;omega,a,m,r,ticks_join S P,hD⟩

end Patience.Orders.Query.RecipeLayerSelectTM2
