module
public import Patience.OrdersRecipeRaisedPowerPrefixTM2
public import Patience.OrdersCapIncrementTM2
public import Patience.OrdersRecipeRaisedScaleTM2

/-! # Exact source raisedFactor with physical TM2 ownership
After the actual exponentiation prefix, add one then multiply by thirty-six.
The selected power bank and increment output are each passed in place.
The complete surviving source frame supports the charged descent reset. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeRaisedFactorTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
open RecipeRaisedPowerPrefixTM2 (terminal)

abbrev Pref := RecipeRaisedPowerPrefixTM2.Bank
abbrev Add := CapIncrementTM2.Bank
abbrev Scale := RecipeRaisedScaleTM2.Bank
abbrev Bank := Pref ⊕ (Add ⊕ Scale)
abbrev Alphabet : Bank → Type
  | .inl k => RecipeRaisedPowerPrefixTM2.Alphabet k
  | .inr (.inl k) => CapIncrementTM2.Alphabet k
  | .inr (.inr k) => RecipeRaisedScaleTM2.Alphabet k
abbrev Stacks := ∀ k : Bank, List (Alphabet k)
abbrev Register := CapIncrementTM2.Register

inductive Phase
  | pref (q : RecipeRaisedPowerPrefixTM2.Phase)
  | prepare (a : Bool)
  | incr (a : Bool) (q : CapIncrementTM2.Phase)
  | scale (a : Bool) (q : RecipeRaisedScaleTM2.Phase)
  | done (a : Bool)

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def powerKey (a : Bool) : Pref := if a then .inr (.inr (.inl .a1)) else .inr (.inr (.inl .a0))

def addSlot (a : Bool) : Add → Bank
  | .source => .inl (powerKey a)
  | k => .inr (.inl k)

def scaleSlot : Scale → Bank
  | .source => .inr (.inl .out)
  | .template => .inl (.inr (.inl .src))
  | k => .inr (.inr k)

def prefLayout : Layout RecipeRaisedPowerPrefixTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def addLayout (a : Bool) : Layout CapIncrementTM2.Alphabet Alphabet :=
  ⟨⟨addSlot a, by intro k l h; cases a <;> cases k <;> cases l <;> simp_all [addSlot,powerKey]⟩,
    fun k => match k with
      | .source => by cases a <;> exact Equiv.refl Bool
      | .litSave | .litRev | .literal | .saveL | .saveR | .reverse | .packet | .acc | .out => Equiv.refl Bool⟩

def scaleLayout : Layout RecipeRaisedScaleTM2.Alphabet Alphabet :=
  ⟨⟨scaleSlot,by intro k l h; cases k <;> cases l <;> simp_all [scaleSlot]⟩,
    fun k => match k with
      | .source | .template | .litSave | .litRev | .literal | .wireSave | .rev | .out | .mulSave | .packet | .inner _ =>
        Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .pref q => relocate prefLayout Phase.pref (fun r => .prepare (r.getD false))
      (RecipeRaisedPowerPrefixTM2.machine q)
  | .prepare a => .load (fun _ => none) (.goto (fun _ => .incr a (.lit (.take (.literal 1)))))
  | .incr a q => relocate (addLayout a) (Phase.incr a) (fun _ => .scale a (.lit .take))
      (CapIncrementTM2.machine q)
  | .scale a q => relocate scaleLayout (Phase.scale a) (fun _ => .done a) (RecipeRaisedScaleTM2.machine q)
  | .done a => .load (fun _ => some a) .halt

def initial (j : List Unit) (t : List Bool) (v : Register) : Cfg :=
  ⟨some (.pref (.seed false)),v,fun
    | .inl k => RecipeRaisedPowerPrefixTM2.owned j t [] k
    | .inr _ => []⟩

def finished (j : List Unit) (t three p one a thirtysix out : List Bool) (side : Bool) : Stacks
  | .inl k => terminal j t three p side k
  | .inr (.inl k) => CapIncrementTM2.owned [] one a k
  | .inr (.inr k) => RecipeRaisedScaleTM2.owned [] [] thirtysix out k

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | pref q => rw [machine,relocate_calls];exact RecipeRaisedPowerPrefixTM2.stack_calls q
  | incr a q => rw [machine,relocate_calls];exact CapIncrementTM2.stack_calls q
  | scale a q => rw [machine,relocate_calls];exact RecipeRaisedScaleTM2.stack_calls q
  | prepare | done => exact Nat.zero_le _

private theorem prefView (s : Stacks) (k : Pref) : project prefLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

private theorem add_source (s : Stacks) (a : Bool) :
    project (addLayout a) s CapIncrementTM2.Bank.source=RecipeRaisedPowerPrefixTM2.powResult (fun k => s (.inl k)) a := by
  cases a <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

private theorem add_other (s : Stacks) (a : Bool) (k : Add) (h : k≠.source) :
    project (addLayout a) s k=s (.inr (.inl k)) := by
  cases k <;> first | exact False.elim (h rfl) |
    (change List.map id _=_;rw [List.map_id_fun];rfl)

private def scaleBank (s : Stacks) : Scale → List Bool
  | .source => s (.inr (.inl .out))
  | .template => s (.inl (.inr (.inl .src)))
  | k => s (.inr (.inr k))

private theorem scaleView (s : Stacks) (k : Scale) : project scaleLayout s k=scaleBank s k := by
  cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

def price (j w : ℕ) := RecipeRaisedPowerPrefixTM2.price j w + 26*w+14 + RecipeRaisedScaleTM2.price w + 2

theorem encoded_raised {j w : ℕ} (t : List Bool) (ht : t.length=w) (hf : raisedFactor j<2^w)
    (v : Register) :
    let p := 3^(2*j+1)
    ∃ k≤price j w, ∃ side, Ticks (TM2.step machine) k (initial (List.replicate j ()) t v)
      ⟨none,some side,finished (List.replicate j ()) t (bits w 3) (bits w p) (bits w 1)
        (bits w (p+1)) (bits w 36) (bits w (raisedFactor j)) side⟩ := by
  intro p
  let u := List.replicate j ()
  let three := bits w 3
  let power := bits w p
  let one := bits w 1
  let a := bits w (p+1)
  let thirtysix := bits w 36
  let out := bits w (raisedFactor j)
  have hval : raisedFactor j=36*(p+1) := by unfold raisedFactor p; congr 2
  have hf' : 36*(p+1)<2^w := by rwa [hval] at hf
  have h36 : 36<2^w := by
    have hp : 0<p := by unfold p; positivity
    omega
  have h3 : 3<2^w := by omega
  have hp : p<2^w := by omega
  have ha : p+1<2^w := by omega
  obtain ⟨i,hi,s,d,hI,_,_,_,_,hPower,hFrame⟩ :=
    RecipeRaisedPowerPrefixTM2.encoded_base_power t ht h3 hp v
  have h0 : Related prefLayout Phase.pref (fun r => .prepare (r.getD false))
      (RecipeRaisedPowerPrefixTM2.initial u t v) (initial u t v) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    rw [prefView];rfl
  obtain ⟨b,hS,hP,hF⟩ := halt_to_next prefLayout Phase.pref (fun r => .prepare (r.getD false))
    RecipeRaisedPowerPrefixTM2.machine machine (fun _ => rfl) hI h0
  have hPref (k : Pref) : b (.inl k)=terminal u t three power d k := by
    have e := congrFun hP k
    rw [prefView,hFrame] at e
    exact e
  have hInit (k : Add ⊕ Scale) : b (.inr k)=[] := hF _ (by intro j eq;cases eq)
  have step : Ticks (TM2.step machine) 1 ⟨some (.prepare d),some d,b⟩
      ⟨some (.incr d (.lit (.take (.literal 1)))),none,b⟩ := ticks_one rfl
  obtain ⟨k,hk,r,hK⟩ := CapIncrementTM2.encoded_increment ha
  have h1 : Related (addLayout d) (Phase.incr d) (fun _ => .scale d (.lit .take))
      (CapIncrementTM2.input power) (⟨some (.incr d (.lit (.take (.literal 1)))),none,b⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    cases j with
    | source =>
      rw [add_source]
      cases d
      · have e := congrFun hP (.inr (.inr (.inl .a0)))
        rw [prefView] at e
        exact e.trans hPower
      · have e := congrFun hP (.inr (.inr (.inl .a1)))
        rw [prefView] at e
        exact e.trans hPower
    | _ => rw [add_other _ _ _ (by decide)]; exact hInit _
  obtain ⟨c,hC,hQ,hG⟩ := halt_to_next (addLayout d) (Phase.incr d) (fun _ => .scale d (.lit .take))
    CapIncrementTM2.machine machine (fun _ => rfl) hK h1
  have hA : c (.inr (.inl .out))=a := by
    have e := congrFun hQ CapIncrementTM2.Bank.out
    rwa [add_other _ _ _ (by decide)] at e
  have hFresh (j : Scale) : c (.inr (.inr j))=[] := by
    exact (hG _ (by intro k;cases d <;> cases k <;> intro eq <;> cases eq)).trans (hInit _)
  obtain ⟨l,hl,z,hL⟩ := RecipeRaisedScaleTM2.encoded_scale t ht h36 ha hf' r
  have h2 : Related scaleLayout (Phase.scale d) (fun _ => .done d) (RecipeRaisedScaleTM2.input t a r)
      (⟨some (.scale d (.lit .take)),r,c⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    rw [scaleView]
    cases j with
    | source => exact hA
    | template =>
      have he : ∀ k, Sum.inl (Sum.inr (Sum.inl .src))≠addSlot d k := by
        intro k; cases d <;> cases k <;> intro eq <;> cases eq
      exact (hG _ he).trans (hPref _)
    | _ => exact hFresh _
  obtain ⟨f,hV,hU,hJ⟩ := halt_to_next scaleLayout (Phase.scale d) (fun _ => .done d)
    RecipeRaisedScaleTM2.machine machine (fun _ => rfl) hL h2
  have hOld (j : Pref) (h : j≠.inr (.inl .src)) : f (.inl j)=c (.inl j) :=
    hJ _ (by intro k;cases k <;> intro eq <;> first | exact h (Sum.inl_injective eq) | cases eq)
  have hSource (j : Pref) (h : j=powerKey d) : c (.inl j)=terminal u t three power d j := by
    subst j
    have e := congrFun hQ CapIncrementTM2.Bank.source
    rw [add_source] at e
    cases d <;> exact e
  have hOther (j : Pref) (h : j≠powerKey d) : c (.inl j)=terminal u t three power d j := by
    have ne : ∀ k, Sum.inl j≠addSlot d k := by
      intro k;cases k <;> intro en <;> first | exact h (Sum.inl_injective en) | cases en
    exact (hG _ ne).trans (hPref _)
  have hDone : f=finished u t three power one a thirtysix out d := by
    funext j
    cases j with
    | inl j =>
      by_cases h : j=.inr (.inl .src)
      · subst j
        have e := congrFun hU RecipeRaisedScaleTM2.Bank.template
        rw [scaleView] at e
        exact e
      · exact (hOld j h).trans (if h : j=powerKey d then hSource j h else hOther j h)
    | inr j =>
      cases j with
      | inl j =>
        cases j with
        | out =>
          have e := congrFun hU RecipeRaisedScaleTM2.Bank.source
          rw [scaleView] at e
          exact e
        | source =>
          exact (hJ _ (by intro k;cases k <;> intro eq <;> cases eq)).trans (hInit _ |> fun h =>
            (hG _ (by intro k;cases d <;> cases k <;> intro eq <;> cases eq)).trans h)
        | litSave =>
          have e := congrFun hQ CapIncrementTM2.Bank.litSave
          rw [add_other _ _ _ (by decide)] at e
          exact (hJ _ (by intro k;cases k <;> intro eq <;> cases eq)).trans e
        | litRev =>
          have e := congrFun hQ CapIncrementTM2.Bank.litRev
          rw [add_other _ _ _ (by decide)] at e
          exact (hJ _ (by intro k;cases k <;> intro eq <;> cases eq)).trans e
        | literal =>
          have e := congrFun hQ CapIncrementTM2.Bank.literal
          rw [add_other _ _ _ (by decide)] at e
          exact (hJ _ (by intro k;cases k <;> intro eq <;> cases eq)).trans e
        | saveL =>
          have e := congrFun hQ CapIncrementTM2.Bank.saveL
          rw [add_other _ _ _ (by decide)] at e
          exact (hJ _ (by intro k;cases k <;> intro eq <;> cases eq)).trans e
        | saveR =>
          have e := congrFun hQ CapIncrementTM2.Bank.saveR
          rw [add_other _ _ _ (by decide)] at e
          exact (hJ _ (by intro k;cases k <;> intro eq <;> cases eq)).trans e
        | reverse =>
          have e := congrFun hQ CapIncrementTM2.Bank.reverse
          rw [add_other _ _ _ (by decide)] at e
          exact (hJ _ (by intro k;cases k <;> intro eq <;> cases eq)).trans e
        | packet =>
          have e := congrFun hQ CapIncrementTM2.Bank.packet
          rw [add_other _ _ _ (by decide)] at e
          exact (hJ _ (by intro k;cases k <;> intro eq <;> cases eq)).trans e
        | acc =>
          have e := congrFun hQ CapIncrementTM2.Bank.acc
          rw [add_other _ _ _ (by decide)] at e
          exact (hJ _ (by intro k;cases k <;> intro eq <;> cases eq)).trans e
      | inr j =>
        have e := congrFun hU j
        rw [scaleView] at e
        cases j with
        | source | template =>
          exact (hJ _ (by intro k;cases k <;> intro eq <;> cases eq)).trans (hFresh _)
        | out => exact e.trans (by change bits w (36*(p+1))=bits w (raisedFactor j); rw [hval])
        | _ => exact e
  have stop : Ticks (TM2.step machine) 1 ⟨some (.done d),z,f⟩ ⟨none,some d,f⟩ := ticks_one rfl
  have hA₁ := ticks_join hS step
  have hB := ticks_join hA₁ hC
  have hD := ticks_join hB hV
  rw [hDone] at hD stop
  refine ⟨_,?_,d,ticks_join hD stop⟩
  unfold price
  omega

end Patience.Orders.Query.RecipeRaisedFactorTM2
