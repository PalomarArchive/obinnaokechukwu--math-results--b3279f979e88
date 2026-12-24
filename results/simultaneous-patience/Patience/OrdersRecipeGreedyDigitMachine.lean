module
public import Patience.OrdersRecipeGeneratedGreedyTrial

/-! # Exact short-circuit source greedy digit
Test candidates by the actual generated/cleaned physical trial,
descending through the finite 12-to-1 control states. Keep every
real caller bank at each failure. Zero is not tested. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGreedyDigitMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit

structure Input where
  level : Tape
  template : Word
  cap : Word
  product : Word
  suffix : Word

inductive Config
  | ready (m : Fin 13) (p : Input)
  | trial (m : Fin 13) (c : RecipeGeneratedGreedyTrial.Config)
  | done (m : Fin 13) (p : Input)

abbrev Control := Fin 13 ⊕ ((Fin 13 × RecipeGeneratedGreedyTrial.Control) ⊕ Fin 13)

def control : Config → Control
  | .ready m _ => .inl m
  | .trial m q => .inr (.inl (m,RecipeGeneratedGreedyTrial.control q))
  | .done m _ => .inr (.inr m)

def prev (m : Fin 13) : Fin 13 := ⟨m.val-1,by omega⟩

def step : Config → Config
  | .ready m p =>
    if m.val=0 then .done m p
    else .trial m (RecipeGeneratedGreedyTrial.start p.level p.template m p.cap p.product p.suffix)
  | .trial m (.done p r c z b) =>
    if b then .done m ⟨p.level,p.template,r,c,z⟩ else .ready (prev m) ⟨p.level,p.template,r,c,z⟩
  | .trial m q => .trial m (RecipeGeneratedGreedyTrial.step q)
  | .done m p => .done m p

def result : Config → Option (Fin 13)
  | .done m _ => some m
  | _ => none

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def Within (n : ℕ) (c z : Config) : Prop := ∃ k≤n, run k c=z

theorem join {n k : ℕ} {c d e : Config} (h : Within n c d) (g : Within k d e) :
    Within (n+k) c e := by
  obtain ⟨i,hi,hc⟩ := h
  obtain ⟨j,hj,hd⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [run_add,hc,hd]⟩

theorem one {c d : Config} (h : step c=d) : Within 1 c d := ⟨1,le_rfl,h⟩

theorem lift {C : Type} (f : C → Config) (r : ℕ → C → C) (s : C → C) (stop : C → Prop)
    (zero : ∀ x, r 0 x=x) (succ : ∀ n x, r (n+1) x=r n (s x))
    (stable : ∀ x, stop x → s x=x)
    (drive : ∀ x, ¬stop x → step (f x)=f (s x))
    (n : ℕ) (a z : C) (e : r n a=z) : Within n (f a) (f z) := by
  have still (x : C) (h : stop x) : ∀ i, r i x=x := by
    intro i
    induction i with
    | zero => exact zero _
    | succ i ih => rwa [succ,stable _ h]
  induction n generalizing a with
  | zero =>
    rw [zero] at e
    subst z
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    classical
    by_cases h : stop a
    · rw [still _ h] at e
      subst z
      exact ⟨0,Nat.zero_le _,rfl⟩
    · rw [succ] at e
      obtain ⟨k,hk,he⟩ := ih (s a) e
      exact ⟨k+1,by omega,by simpa only [run,drive _ h] using he⟩

theorem trial_lift (m : Fin 13) (k : ℕ) (a q : RecipeGeneratedGreedyTrial.Config)
    (h : RecipeGeneratedGreedyTrial.Within k a q) : Within k (.trial m a) (.trial m q) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.trial m) RecipeGeneratedGreedyTrial.run RecipeGeneratedGreedyTrial.step
    (fun q => ∃ p r c z b, q=.done p r c z b) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro q ⟨p,r,c,z,b,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,_,rfl⟩)) i a q he
  exact ⟨l,hl.trans hi,eq⟩

def trialMajorant (w j : ℕ) := ∑ m : Fin 13, RecipeGeneratedGreedyTrial.price w j m

def price (w j a : ℕ) := a*(trialMajorant w j+2)+1

theorem one_trial_le (w j : ℕ) (m : Fin 13) :
    RecipeGeneratedGreedyTrial.price w j m≤trialMajorant w j :=
  Finset.single_le_sum (f := fun m : Fin 13 => RecipeGeneratedGreedyTrial.price w j m)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)

private theorem ready_positive (m : Fin 13) (p : Input) (h : m.val≠0) :
    step (.ready m p)=.trial m (RecipeGeneratedGreedyTrial.start p.level p.template m p.cap p.product p.suffix) := by
  simp only [step,h,ite_false]

private theorem failed_trial (m : Fin 13) (p : Input) :
    step (.trial m (.done ⟨p.level,p.template⟩ p.cap p.product p.suffix false))=.ready (prev m) p := by
  cases p
  rfl

private theorem success_trial (m : Fin 13) (p : Input) :
    step (.trial m (.done ⟨p.level,p.template⟩ p.cap p.product p.suffix true))=.done m p := by
  cases p
  rfl

private theorem choose_assuming (oracle : ℕ → Bool × ℕ) (p : Input) (B : ℕ) (a : ℕ) (ha : a≤12)
    (h : ∀ m : Fin 13, m.val≤a →
      Within B (.trial m (RecipeGeneratedGreedyTrial.start p.level p.template m p.cap p.product p.suffix))
        (.trial m (.done ⟨p.level,p.template⟩ p.cap p.product p.suffix (oracle m.val).1))) :
    ∃ m : Fin 13, Within (a*(B+2)+1) (.ready ⟨a,by omega⟩ p) (.done m p) ∧
      m.val=(chooseDigit oracle a).1 := by
  induction a with
  | zero =>
    refine ⟨0,⟨1,by simp only [Nat.zero_mul,Nat.zero_add,Nat.le_refl],?_⟩,rfl⟩
    rfl
  | succ a ih =>
    let m : Fin 13 := ⟨a+1,by omega⟩
    have h0 := ready_positive m p (Nat.succ_ne_zero a)
    have H := join (one h0) (h m (le_refl _))
    cases hb : (oracle (a+1)).1
    · have e1 : step (.trial m (.done ⟨p.level,p.template⟩ p.cap p.product p.suffix (oracle m.val).1))=
        .ready (prev m) p := by
        change (oracle m.val).1=false at hb
        rw [hb]
        exact failed_trial m p
      obtain ⟨d,hd,he⟩ := ih (by omega) (fun i hi => h i (by omega))
      have H2 := join (join H (one e1)) hd
      have hcost : 1+B+1+(a*(B+2)+1)=(a+1)*(B+2)+1 := by
        rw [Nat.succ_mul a (B+2)]; omega
      rw [hcost] at H2
      exact ⟨d,H2,by simpa only [chooseDigit,hb,Bool.false_eq_true,ite_false] using he⟩
    · have e1 : step (.trial m (.done ⟨p.level,p.template⟩ p.cap p.product p.suffix (oracle m.val).1))=
        .done m p := by
        change (oracle m.val).1=true at hb
        rw [hb]
        exact success_trial m p
      obtain ⟨k,hk,eq⟩ := join H (one e1)
      refine ⟨m,⟨k,?_,eq⟩,?_⟩
      · rw [Nat.succ_mul a (B+2)]
        omega
      · simp only [m,chooseDigit,hb,ite_true]

theorem physical_choose (L R c j z : ℕ) (t : Word) (ht : t.length=W L R)
    (hc : 0<c) (hz : 0<z) (hj : j+1≤L) (h : c*baseFactor j^12*z≤R) (a : ℕ) (ha : a≤12) :
    let w := W L R
    let p : Input := ⟨List.replicate j (),t,bits w R,bits w c,bits w z⟩
    ∃ m : Fin 13, Within (price w j a) (.ready ⟨a,by omega⟩ p) (.done m p) ∧
      m.val=(chooseDigit (trialPrepared L R c j z) a).1 := by
  let w := W L R
  let p : Input := ⟨List.replicate j (),t,bits w R,bits w c,bits w z⟩
  refine choose_assuming (trialPrepared L R c j z) p (trialMajorant w j) a ha ?_
  intro m hm
  obtain ⟨i,hi,he⟩ := RecipeGeneratedGreedyTrial.physical_trialPrepared L R c j z m t ht hc hz hj h
  exact trial_lift m _ _ _ ⟨i,hi.trans (one_trial_le w j m),he⟩

theorem physical_digit (L R c j z : ℕ) (t : Word) (ht : t.length=W L R)
    (hc : 0<c) (hz : 0<z) (hj : j+1≤L) (h : c*baseFactor j^12*z≤R) :
    let w := W L R
    let p : Input := ⟨List.replicate j (),t,bits w R,bits w c,bits w z⟩
    ∃ m : Fin 13, Within (price w j 12) (.ready 12 p) (.done m p) ∧ m.val=pick R c j z := by
  obtain ⟨m,hm,he⟩ := physical_choose L R c j z t ht hc hz hj h 12 (le_refl _)
  have hs := (chooseDigit_spec (trialPrepared L R c j z) (fun m => c*exchange j m*z≤R)
    12 _ (fun i hi => trialPrepared_spec L R c j z i hc hz hj hi h)).1
  exact ⟨m,hm,he.trans hs⟩

end Patience.Orders.Query.RecipeGreedyDigitMachine
