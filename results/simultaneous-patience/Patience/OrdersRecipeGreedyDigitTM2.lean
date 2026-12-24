module
public import Patience.OrdersRecipeGeneratedTrialTM2
public import Patience.OrdersRecipeGreedyDigitMachine

/-! # Literal descending finite digit search on the actual stored frame

Each positive candidate executes its original physically generated
trial and resets its scratch. The zero fallback is never tested.
A successful candidate short-circuits into its finite selected label. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGreedyDigitTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Bank := RecipeGeneratedTrialTM2.Bank
abbrev Alphabet := RecipeGeneratedTrialTM2.Alphabet
abbrev Register := RecipeGeneratedTrialTM2.Register
abbrev Stacks := RecipeGeneratedTrialTM2.Stacks
inductive Phase
  | ready (m : Fin 13)
  | trial (m : Fin 13) (q : RecipeGeneratedTrialTM2.Phase)
  | after (m : Fin 13)
  | selected (m : Fin 13)
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def machine : Phase → Stmt
  | .ready m =>
    if m.val=0 then .goto (fun _ => .selected m)
    else .goto (fun _ => .trial m (.generate (.generate (.base m (.pref (.seed false))))))
  | .trial m q => relocate StackActiveRetag.layout (Phase.trial m) (fun _ => .after m)
      (RecipeGeneratedTrialTM2.machine q)
  | .after m => .goto (fun r => if r.getD false then .selected m else .ready (RecipeGreedyDigitMachine.prev m))
  | .selected _ => .halt

def initial (m : Fin 13) (u : List Unit) (t R C Z : List Bool) (v : Register) : Cfg :=
  ⟨some (.ready m),v,RecipeGeneratedTrialTM2.finished u t R C Z⟩

def trialMajorant (j w : ℕ) := ∑ m : Fin 13, RecipeGeneratedTrialTM2.price j w m
def price (j w a : ℕ) := a*(trialMajorant j w+2)+1

theorem stack_calls (q : Phase) : stackCalls (machine q)≤1 := by
  cases q with
  | ready m =>
    simp only [machine]
    split <;> exact Nat.zero_le _
  | trial m q => rw [machine,relocate_calls]; exact RecipeGeneratedTrialTM2.stack_calls q
  | after | selected => exact Nat.zero_le _

theorem one_trial_le (j w : ℕ) (m : Fin 13) :
    RecipeGeneratedTrialTM2.price j w m≤trialMajorant j w :=
  Finset.single_le_sum (f := fun m : Fin 13 => RecipeGeneratedTrialTM2.price j w m)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)

theorem choose_assuming (oracle : ℕ → Bool × ℕ) (u : List Unit) (t R C Z : List Bool) (B a : ℕ)
    (ha : a≤12)
    (fit : ∀ (m : Fin 13) (v : Register), m.val≤a → ∃ k≤B,
      Ticks (TM2.step RecipeGeneratedTrialTM2.machine) k (RecipeGeneratedTrialTM2.initial m u t R C Z v)
        ⟨none,some (oracle m.val).1,RecipeGeneratedTrialTM2.finished u t R C Z⟩)
    (v : Register) :
    ∃ k≤a*(B+2)+1, ∃ m : Fin 13, ∃ r,
      Ticks (TM2.step machine) k (initial ⟨a,by omega⟩ u t R C Z v)
        ⟨some (.selected m),r,RecipeGeneratedTrialTM2.finished u t R C Z⟩ ∧
        m.val=(chooseDigit oracle a).1 := by
  let s := RecipeGeneratedTrialTM2.finished u t R C Z
  induction a generalizing v with
  | zero =>
    refine ⟨1,by simp only [Nat.zero_mul,Nat.zero_add,Nat.le_refl],0,v,ticks_one rfl,rfl⟩
  | succ a ih =>
    let m : Fin 13 := ⟨a+1,by omega⟩
    have hpos : m.val≠0 := Nat.succ_ne_zero a
    have first : Ticks (TM2.step machine) 1 (initial m u t R C Z v)
        ⟨some (.trial m (.generate (.generate (.base m (.pref (.seed false)))))),v,s⟩ := by
      apply ticks_one
      simp only [initial,TM2.step,machine,hpos,ite_false,TM2.stepAux,s]
    obtain ⟨i,hi,I⟩ := fit m v (Nat.le_refl _)
    have hR : Related StackActiveRetag.layout (Phase.trial m) (fun _ => .after m)
        (RecipeGeneratedTrialTM2.initial m u t R C Z v)
        (⟨some (.trial m (.generate (.generate (.base m (.pref (.seed false)))))),v,s⟩ : Cfg) := by
      refine ⟨rfl,rfl,?_⟩
      change project StackActiveRetag.layout s=_
      rw [StackActiveRetag.project_eq,RecipeGeneratedTrialTM2.initial_frame]
    obtain ⟨f,F,FP,_⟩ := halt_to_next StackActiveRetag.layout (Phase.trial m) (fun _ => .after m)
      RecipeGeneratedTrialTM2.machine machine (fun _ => rfl) I hR
    rw [StackActiveRetag.project_eq] at FP
    rw [FP] at F
    have head := ticks_join first F
    cases hp : (oracle (a+1)).1
    · change (oracle m.val).1=false at hp
      rw [hp] at head
      have next : Ticks (TM2.step machine) 1 ⟨some (.after m),some false,s⟩
          (initial (RecipeGreedyDigitMachine.prev m) u t R C Z (some false)) := ticks_one rfl
      obtain ⟨l,hl,d,r,D,hD⟩ := ih (by omega) (fun i v hi => fit i v (by omega)) (some false)
      have result := ticks_join (ticks_join head next) D
      refine ⟨_,?_,d,r,result,?_⟩
      · rw [Nat.succ_mul a (B+2)]; omega
      · simpa only [chooseDigit,show (oracle (a+1)).1=false from hp,Bool.false_eq_true,ite_false] using hD
    · change (oracle m.val).1=true at hp
      rw [hp] at head
      have next : Ticks (TM2.step machine) 1 ⟨some (.after m),some true,s⟩
          ⟨some (.selected m),some true,s⟩ := ticks_one rfl
      refine ⟨_,?_,m,some true,ticks_join head next,?_⟩
      · rw [Nat.succ_mul a (B+2)]; omega
      · simp only [m,chooseDigit,hp,ite_true]

theorem encoded_choose (L R c j z : ℕ) (t : List Bool) (ht : t.length=W L R)
    (hc : 0<c) (hz : 0<z) (hj : j+1≤L) (h : c*baseFactor j^12*z≤R) (a : ℕ) (ha : a≤12)
    (v : Register) :
    let w := W L R
    ∃ k≤price j w a, ∃ m : Fin 13, ∃ r,
      Ticks (TM2.step machine) k (initial ⟨a,by omega⟩ (List.replicate j ()) t (bits w R) (bits w c) (bits w z) v)
        ⟨some (.selected m),r,RecipeGeneratedTrialTM2.finished (List.replicate j ()) t
          (bits w R) (bits w c) (bits w z)⟩ ∧ m.val=(chooseDigit (trialPrepared L R c j z) a).1 := by
  let w := W L R
  refine choose_assuming (trialPrepared L R c j z) (List.replicate j ()) t
    (bits w R) (bits w c) (bits w z) (trialMajorant j w) a ha ?_ v
  intro m v hm
  obtain ⟨i,hi,I⟩ := RecipeGeneratedTrialTM2.encoded_trialPrepared L R c j z m t ht hc hz hj h v
  exact ⟨i,hi.trans (one_trial_le j w m),I⟩

theorem encoded_digit (L R c j z : ℕ) (t : List Bool) (ht : t.length=W L R)
    (hc : 0<c) (hz : 0<z) (hj : j+1≤L) (h : c*baseFactor j^12*z≤R) (v : Register) :
    let w := W L R
    ∃ k≤price j w 12, ∃ m : Fin 13, ∃ r,
      Ticks (TM2.step machine) k (initial 12 (List.replicate j ()) t (bits w R) (bits w c) (bits w z) v)
        ⟨some (.selected m),r,RecipeGeneratedTrialTM2.finished (List.replicate j ()) t
          (bits w R) (bits w c) (bits w z)⟩ ∧ m.val=pick R c j z := by
  obtain ⟨k,hk,m,r,run,he⟩ := encoded_choose L R c j z t ht hc hz hj h 12 (le_refl _) v
  have hs := (chooseDigit_spec (trialPrepared L R c j z) (fun m => c*exchange j m*z≤R)
    12 _ (fun i hi => trialPrepared_spec L R c j z i hc hz hj hi h)).1
  exact ⟨k,hk,m,r,run,he.trans hs⟩

end Patience.Orders.Query.RecipeGreedyDigitTM2
