module
public import Patience.OrdersRecipeRaisedPowerPrefixTM2
public import Patience.OrdersCapIncrementTM2
public import Patience.OrdersRecipePaleyRecordMachine
public import Patience.OrdersStackIndexedDrain

/-! # Actual Paley record arithmetic handoff
Compute 3^(2j+1)+1 by the existing source power and increment, then regenerate
the physical unary degree on the original level/round owners. Exact output
size, degree, retained template/level and three residual arithmetic words.
No record input word or degree tape is supplied by the caller. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePaleyPrepareTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
open RecipeRaisedPowerPrefixTM2 (terminal)

abbrev Pref := RecipeRaisedPowerPrefixTM2.Bank
abbrev Add := CapIncrementTM2.Bank
abbrev Bank := Pref ⊕ Add
abbrev Alphabet : Bank → Type
  | .inl k => RecipeRaisedPowerPrefixTM2.Alphabet k
  | .inr k => CapIncrementTM2.Alphabet k
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Register := Option Bool
inductive Phase
  | pref (p : RecipeRaisedPowerPrefixTM2.Phase)
  | prepare (a : Bool)
  | incr (a : Bool) (p : CapIncrementTM2.Phase)
  | work (a : Bool) (p : RecipeWorkspaceTM2.Phase)
  | trim (a : Bool) (i : Fin 5)
  | done (a : Bool)
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def powerKey (a : Bool) : Pref := if a then .inr (.inr (.inl .a1)) else .inr (.inr (.inl .a0))
def addSlot (a : Bool) : Add → Bank
  | .source => .inl (powerKey a)
  | k => .inr k

abbrev levelBank : Bank := .inl (.inl .ell)
abbrev roundsBank : Bank := .inl (.inl .rounds)
abbrev degreeBank : Bank := .inl (.inl .width)
abbrev templateBank : Bank := .inl (.inr (.inl .src))
abbrev threeBank : Bank := .inl (.inr (.inl .out))
abbrev oneBank : Bank := .inr .literal
abbrev sizeBank : Bank := .inr .out

def prefLayout : Layout RecipeRaisedPowerPrefixTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩
def addLayout (a : Bool) : Layout CapIncrementTM2.Alphabet Alphabet :=
  ⟨⟨addSlot a,by intro k l h; cases a <;> cases k <;> cases l <;> simp_all [addSlot,powerKey]⟩,
    fun k => match k with
      | .source => by cases a <;> exact Equiv.refl Bool
      | .litSave | .litRev | .literal | .saveL | .saveR | .reverse | .packet | .acc | .out => Equiv.refl Bool⟩
def workLayout : Layout RecipeWorkspaceTM2.Alphabet Alphabet :=
  ⟨⟨fun k => .inl (.inl k),fun _ _ h => Sum.inl_injective (Sum.inl_injective h)⟩,fun _ => Equiv.refl Unit⟩

def machine : Phase → Stmt
  | .pref p => relocate prefLayout Phase.pref (fun r => .prepare (r.getD false))
      (RecipeRaisedPowerPrefixTM2.machine p)
  | .prepare a => .load (fun _ => none) (.goto (fun _ => .incr a (.lit (.take (.literal 1)))))
  | .incr a p => relocate (addLayout a) (Phase.incr a) (fun _ => .work a .outer)
      (CapIncrementTM2.machine p)
  | .work a p => relocate workLayout (Phase.work a) (fun _ => .trim a 4)
      (RecipeWorkspaceTM2.machine p)
  | .trim a i => if h : i.val=0 then .goto (fun _ => .done a)
      else .pop degreeBank (fun v _ => v) (.goto (fun _ => .trim a ⟨i.val-1,by omega⟩))
  | .done a => .load (fun _ => some a) .halt

def initial (j : List Unit) (t : List Bool) (v : Register) : Cfg :=
  ⟨some (.pref (.seed false)),v,fun
    | .inl k => RecipeRaisedPowerPrefixTM2.owned j t [] k
    | .inr _ => []⟩
def beforeDegree (j : List Unit) (t three p one a : List Bool) (side : Bool) : Stacks
  | .inl k => terminal j t three p side k
  | .inr k => CapIncrementTM2.owned [] one a k
def finished (j d : List Unit) (t three p one a : List Bool) (side : Bool) : Stacks :=
  update (beforeDegree j t three p one a side) degreeBank d

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | pref p => rw [machine,relocate_calls];exact RecipeRaisedPowerPrefixTM2.stack_calls p
  | incr a p => rw [machine,relocate_calls];exact CapIncrementTM2.stack_calls p
  | work a p => rw [machine,relocate_calls];exact RecipeWorkspaceTM2.stack_calls p
  | trim a i => simp only [machine]; split <;> first | exact Nat.zero_le _ | exact le_rfl
  | prepare | done => exact Nat.zero_le _

private theorem prefView (s : Stacks) (k : Pref) : project prefLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl
private theorem add_source (s : Stacks) (a : Bool) :
    project (addLayout a) s CapIncrementTM2.Bank.source=RecipeRaisedPowerPrefixTM2.powResult (fun k => s (.inl k)) a := by
  cases a <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
private theorem add_other (s : Stacks) (a : Bool) (k : Add) (h : k≠.source) :
    project (addLayout a) s k=s (.inr k) := by
  cases k <;> first | exact False.elim (h rfl) | (change List.map id _=_;rw [List.map_id_fun];rfl)
private theorem workView (s : Stacks) (k : RecipeWorkspaceTM2.Bank) :
    project workLayout s k=s (.inl (.inl k)) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

def price (j w : ℕ) := RecipeRaisedPowerPrefixTM2.price j w + 26*w+14 +
  RecipeWorkspaceTapeMachine.price j 2+8

theorem trim (a : Bool) (n : ℕ) (hn : n<5) (s : Stacks) (t : List Unit) (v : Register)
    (h : s degreeBank=List.replicate n ()++t) :
    Ticks (TM2.step machine) (n+1) ⟨some (.trim a ⟨n,hn⟩),v,s⟩
      ⟨some (.done a),v,update s degreeBank t⟩ := by
  induction n generalizing s with
  | zero =>
    change s degreeBank=t at h
    have hu : update s degreeBank t=s := by rw [←h];exact Function.update_eq_self _ _
    rw [hu]
    exact ticks_one rfl
  | succ n ih =>
    let f := update s degreeBank (List.replicate n ()++t)
    have hs : TM2.step machine ⟨some (.trim a ⟨n+1,hn⟩),v,s⟩=
        some (⟨some (.trim a ⟨n,by omega⟩),v,f⟩ : Cfg) := by
      rw [TM2.step]
      have hm : machine (.trim a ⟨n+1,hn⟩)=
          .pop degreeBank (fun v _ => v) (.goto (fun _ => .trim a ⟨n,by omega⟩)) := rfl
      rw [hm]
      simp only [TM2.stepAux,h,List.replicate_succ,List.cons_append]
      rfl
    have he : f degreeBank=List.replicate n ()++t := Function.update_self _ _ _
    have hk := ih (by omega) f he
    have eq : update f degreeBank t=update s degreeBank t := Function.update_idem _ _ _
    have hk' := congrArg (fun q : Stacks => (⟨some (.done a),v,q⟩ : Cfg)) eq ▸ hk
    exact .cons hs hk'

theorem encoded_prepare {j w : ℕ} (t : List Bool) (ht : t.length=w)
    (hf : size (.paley j)<2^w) (v : Register) :
    let p := 3^(2*j+1)
    ∃ k≤price j w, ∃ side, Ticks (TM2.step machine) k (initial (List.replicate j ()) t v)
      ⟨none,some side,finished (List.replicate j ()) (List.replicate (2*j+1) ())
        t (bits w 3) (bits w p) (bits w 1) (bits w (size (.paley j))) side⟩ := by
  intro p
  let u := List.replicate j ()
  let three := bits w 3
  let power := bits w p
  let one := bits w 1
  let a := bits w (p+1)
  have ha : p+1<2^w := hf
  have hge : 3≤p := by
    have H := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤2*j+1 by omega)
    simpa only [pow_one,p] using H
  have h3 : 3<2^w := by omega
  have hp : p<2^w := by omega
  obtain ⟨i,hi,s,d,hI,_,_,_,_,hPower,hFrame⟩ :=
    RecipeRaisedPowerPrefixTM2.encoded_base_power t ht h3 hp v
  have h0 : Related prefLayout Phase.pref (fun r => .prepare (r.getD false))
      (RecipeRaisedPowerPrefixTM2.initial u t v) (initial u t v) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    rw [prefView];rfl
  obtain ⟨b,hS,hP,hF⟩ := halt_to_next prefLayout Phase.pref (fun r => .prepare (r.getD false))
    RecipeRaisedPowerPrefixTM2.machine machine (fun _ => rfl) hI h0
  have hPref (k : Pref) : b (.inl k)=terminal u t three power d k := by
    have e := congrFun hP k
    rw [prefView,hFrame] at e
    exact e
  have hInit (k : Add) : b (.inr k)=[] := hF _ (by intro j eq;cases eq)
  have step : Ticks (TM2.step machine) 1 ⟨some (.prepare d),some d,b⟩
      ⟨some (.incr d (.lit (.take (.literal 1)))),none,b⟩ := ticks_one rfl
  obtain ⟨k,hk,r,hK⟩ := CapIncrementTM2.encoded_increment ha
  have h1 : Related (addLayout d) (Phase.incr d) (fun _ => .work d .outer)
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
  obtain ⟨c,hC,hQ,hG⟩ := halt_to_next (addLayout d) (Phase.incr d) (fun _ => .work d .outer)
    CapIncrementTM2.machine machine (fun _ => rfl) hK h1
  have hSource (j : Pref) (h : j=powerKey d) : c (.inl j)=terminal u t three power d j := by
    subst j
    have e := congrFun hQ CapIncrementTM2.Bank.source
    rw [add_source] at e
    cases d <;> exact e
  have hOther (j : Pref) (h : j≠powerKey d) : c (.inl j)=terminal u t three power d j := by
    have ne : ∀ k, Sum.inl j≠addSlot d k := by
      intro k;cases k <;> intro en <;> first | exact h (Sum.inl_injective en) | cases en
    exact (hG _ ne).trans (hPref _)
  have hc : c=beforeDegree u t three power one a d := by
    funext z
    cases z with
    | inl z =>
      by_cases h : z=powerKey d
      · exact hSource z h
      · exact hOther z h
    | inr z =>
      by_cases h : z=.source
      · subst z
        exact (hG _ (by intro k;cases d <;> cases k <;> intro e <;> cases e)).trans (hInit _)
      · have e := congrFun hQ z
        rw [add_other _ _ _ h] at e
        cases z <;> first | exact False.elim (h rfl) | exact e
  obtain ⟨l,hl,z,hL⟩ := RecipeWorkspaceTM2.encoded_width j 2 r
  have h2 : Related workLayout (Phase.work d) (fun _ => .trim d 4)
      (RecipeWorkspaceTM2.active (RecipeWorkspaceTapeMachine.start u [(),()]) r)
      (⟨some (.work d .outer),r,c⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext z
    rw [workView,hc]
    cases z <;> rfl
  obtain ⟨f,hT,hX,hY⟩ := halt_to_next workLayout (Phase.work d) (fun _ => .trim d 4)
    RecipeWorkspaceTM2.machine machine (fun _ => rfl) hL h2
  have hF : f=finished u (List.replicate (j*2+5) ()) t three power one a d := by
    funext z
    rcases z with (k|k)
    · rcases k with (k|k)
      · have e := congrFun hX k
        rw [workView] at e
        cases k <;> exact e
      · rw [hY _ (by intro k eq; cases eq),hc]
        rfl
    · rw [hY _ (by intro k eq; cases eq),hc]; rfl
  have hDegree : f degreeBank=List.replicate 4 ()++List.replicate (2*j+1) () := by
    rw [hF,finished,Function.update_self,←List.replicate_add]
    congr 1
    omega
  have hTrim := trim d 4 (by decide) f (List.replicate (2*j+1) ()) z hDegree
  have hDone : update f degreeBank (List.replicate (2*j+1) ())=
      finished u (List.replicate (2*j+1) ()) t three power one a d := by
    rw [hF,finished,finished,Function.update_idem]
  rw [hDone] at hTrim
  have hStop : Ticks (TM2.step machine) 1
      ⟨some (.done d),z,finished u (List.replicate (2*j+1) ()) t three power one a d⟩
      ⟨none,some d,finished u (List.replicate (2*j+1) ()) t three power one a d⟩ := ticks_one rfl
  exact ⟨i+1+k+l+5+1,by unfold price;omega,d,
    ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hS step) hC) hT) hTrim) hStop⟩
end Patience.Orders.Query.RecipePaleyPrepareTM2
