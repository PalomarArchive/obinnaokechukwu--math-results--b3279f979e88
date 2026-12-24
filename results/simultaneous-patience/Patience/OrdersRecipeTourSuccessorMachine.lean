module
public import Patience.OrdersRecipeTourSuccessorChoice

/-! # Complete physical source successorRun
Run the actual originating tests, then exactly the selected stored-word
continuation: wrap, increment followed by equality to the order, or keep.
An absent source target is a finite terminal tag, not a synthesized word. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourSuccessorMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Choice := RecipeTourSuccessorChoice.Config
abbrev Wrap := RecipeTourWrapMachine.Config
abbrev Add := CapArithmeticMachine.Config
abbrev Eq := RecipeTourEqualityMachine.Config

inductive Config
  | choose (r : Word) (c : Choice)
  | wrap (p : Choice) (c : Wrap)
  | increment (r : Word) (p : Choice) (c : Add)
  | compare (p : Choice) (a : CapArithmeticMachine.Result) (c : Eq)
  | done (p : Choice) (a : CapArithmeticMachine.Result) (c : RecipeTourEqualityMachine.Output)
deriving DecidableEq, Repr

abbrev Control := RecipeTourSuccessorChoice.Control ⊕ (RecipeTourWrapMachine.Control ⊕
  (CapArithmeticMachine.Control ⊕ (RecipeTourEqualityMachine.Control ⊕ Bool)))

def control : Config → Control
  | .choose _ c => .inl (RecipeTourSuccessorChoice.control c)
  | .wrap _ c => .inr (.inl (RecipeTourWrapMachine.control c))
  | .increment _ _ c => .inr (.inr (.inl (CapArithmeticMachine.control c)))
  | .compare _ _ c => .inr (.inr (.inr (.inl (RecipeTourEqualityMachine.control c))))
  | .done _ _ c => .inr (.inr (.inr (.inr c.equal)))

def step : Config → Config
  | .choose r (.wrapJ j a) => .wrap (.wrapJ [] a) (RecipeTourWrapMachine.start r j)
  | .choose r (.wrapI f c) =>
      .wrap (.wrapI f {c with left := []}) (RecipeTourWrapMachine.start r c.left)
  | .choose r (.incrementI x a b) =>
      .increment r (.incrementI [] a b) (CapArithmeticMachine.start .add1 x)
  | .choose r c => .choose r (RecipeTourSuccessorChoice.step c)
  | .wrap p c => .wrap p (RecipeTourWrapMachine.step c)
  | .increment r p (.done d) =>
      .compare p {d with out := []} (RecipeTourEqualityMachine.start d.out r)
  | .increment r p c => .increment r p (CapArithmeticMachine.step c)
  | .compare p d (.done c) => .done p d c
  | .compare p d c => .compare p d (RecipeTourEqualityMachine.step c)
  | q => q

def start (r i j : Word) : Config := .choose r (RecipeTourSuccessorChoice.start i j)

def result : Config → Option (Option Word)
  | .choose _ (.keepI _ z) => some (some z.left)
  | .wrap _ w => (RecipeTourWrapMachine.result w).map some
  | .done _ _ z => some (if z.equal then none else some z.left)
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

theorem widen {n m : ℕ} {a z : Config} (hn : n≤m) (h : Within n a z) : Within m a z := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk.trans hn,he⟩

theorem choice_lift (r : Word) {n : ℕ} {x z : Choice}
    (h : RecipeTourSuccessorChoice.Within n x z) : Within n (.choose r x) (.choose r z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.choose r) RecipeTourSuccessorChoice.run RecipeTourSuccessorChoice.step
    (fun c => (∃ j a, c=.wrapJ j a) ∨ (∃ i a b, c=.incrementI i a b) ∨ ∃ f a, c=.wrapI f a)
    (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c (⟨j,a,rfl⟩|⟨i,a,b,rfl⟩|⟨f,a,rfl⟩) <;> rfl)
    (by intro c hc; cases c <;> first | rfl |
      exact False.elim (hc (.inl ⟨_,_,rfl⟩)) |
      exact False.elim (hc (.inr (.inl ⟨_,_,_,rfl⟩))) |
      exact False.elim (hc (.inr (.inr ⟨_,_,rfl⟩)))) k x z he)

theorem wrap_lift (p : Choice) {n : ℕ} {x z : Wrap}
    (h : RecipeTourWrapMachine.Within n x z) : Within n (.wrap p x) (.wrap p z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.wrap p) RecipeTourWrapMachine.run RecipeTourWrapMachine.step
    (fun _ => False) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ h => h.elim) (fun _ _ => rfl) k x z he)

theorem add_lift (r : Word) (p : Choice) {n : ℕ} {x z : Add}
    (h : CapArithmeticMachine.Within n x z) : Within n (.increment r p x) (.increment r p z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.increment r p) CapArithmeticMachine.run CapArithmeticMachine.step
    (fun c => ∃ z, c=.done z) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨z,rfl⟩;rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) k x z he)

theorem eq_lift (p : Choice) (a : CapArithmeticMachine.Result) {n : ℕ} {x z : Eq}
    (h : RecipeTourEqualityMachine.Within n x z) : Within n (.compare p a x) (.compare p a z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.compare p a) RecipeTourEqualityMachine.run RecipeTourEqualityMachine.step
    (fun c => ∃ z, c=.done z) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨z,rfl⟩;rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) k x z he)

def price (w : ℕ) : ℕ := 145*w+79

def continuation (w r : ℕ) : RecipeTourSuccessorChoice.Choice → Option Word
  | .wrapJ x | .wrapI x => some (bits w (wrapRun w r (value x)).1)
  | .keepI x => some x
  | .incrementI x =>
    let n := (plus w (value x) 1).1
    if (eqRun w n r).1 then none else some (bits w n)

theorem continuation_eq {w r i j : ℕ} (hi : i<2^w) (hj : j<2^w) :
    continuation w r (RecipeTourSuccessorChoice.sourceChoice w i j)=
      (successorRun w r i j).1.map (bits w) := by
  unfold RecipeTourSuccessorChoice.sourceChoice successorRun
  by_cases a : (conditional w 0 i).1.2
  · simp only [ite_eq_left a,continuation,value_bits hj,Option.map_some]
  by_cases b : (conditional w 0 j).1.2
  · simp only [ite_eq_right a,ite_eq_left b,continuation,value_bits hi]
    split <;> rfl
  simp only [ite_eq_right a,ite_eq_right b]
  split <;> simp only [continuation,value_bits hi,Option.map_some]

theorem physical_increment (p : Choice) {w r i : ℕ} (hr : r<2^w) (hi : i+1<2^w) :
    ∃ z, Within (68*w+37) (.increment (bits w r) p (CapArithmeticMachine.start .add1 (bits w i))) z ∧
      result z=some (continuation w r (.incrementI (bits w i))) := by
  let rs := bits w r
  let a : CapArithmeticMachine.Result := ⟨bits w i,bits w 1,[],[],bits w (i+1)⟩
  let a' : CapArithmeticMachine.Result := {a with out := []}
  let x := bits w (i+1)
  let f := conditional w (i+1) r
  let g := conditional w r (i+1)
  let b : RecipeTourEqualityMachine.Output := ⟨x,rs,bits w f.1.1,bits w g.1.1,(eqRun w (i+1) r).1⟩
  have H0 := add_lift rs p (CapArithmeticMachine.physical_add1 hi)
  have E0 : step (.increment rs p (.done a))=.compare p a' (RecipeTourEqualityMachine.start x rs) := rfl
  have H1 := eq_lift p a' (RecipeTourEqualityMachine.physical_equality hi hr)
  have E1 : step (.compare p a' (.done b))=.done p a' b := rfl
  refine ⟨_,widen (by unfold RecipeTourEqualityMachine.price;omega) (join (join (join H0 (one E0)) H1) (one E1)),?_⟩
  have hi' : i<2^w := by omega
  simp [result,continuation,b,x,value_bits hi',plus_spec hi]

theorem physical_successor {w r i j : ℕ} (hr : r<2^w) (hi : i+1<2^w) (hj : j+1<2^w) :
    ∃ z, Within (price w) (start (bits w r) (bits w i) (bits w j)) z ∧
      result z=some ((successorRun w r i j).1.map (bits w)) := by
  have hi' : i<2^w := by omega
  have hj' : j<2^w := by omega
  rw [←continuation_eq (r:=r) hi' hj']
  obtain ⟨z,hz,he⟩ := RecipeTourSuccessorChoice.physical_choice hi' hj'
  have H := choice_lift (bits w r) hz
  let rs := bits w r
  cases hc : RecipeTourSuccessorChoice.sourceChoice w i j with
  | wrapJ x =>
    have ex : x=bits w j := by
      unfold RecipeTourSuccessorChoice.sourceChoice at hc
      repeat' split at hc
      all_goals simp_all
    subst x
    rw [hc] at he
    cases z <;> simp [RecipeTourSuccessorChoice.result] at he
    rename_i y a
    subst y
    obtain ⟨v,hv,ev⟩ := RecipeTourWrapMachine.physical_wrap hr hj
    have E : step (.choose rs (.wrapJ (bits w j) a))=
        .wrap (.wrapJ [] a) (RecipeTourWrapMachine.start rs (bits w j)) := rfl
    exact ⟨_,widen (by unfold price RecipeTourSuccessorChoice.price RecipeTourWrapMachine.price;omega)
      (join (join H (one E)) (wrap_lift (.wrapJ [] a) hv)),
      by simp [result,continuation,ev,value_bits hj']⟩
  | incrementI x =>
    have ex : x=bits w i := by
      unfold RecipeTourSuccessorChoice.sourceChoice at hc
      repeat' split at hc
      all_goals simp_all
    subst x
    rw [hc] at he
    cases z <;> simp [RecipeTourSuccessorChoice.result] at he
    rename_i x a b
    subst x
    let p : Choice := .incrementI [] a b
    obtain ⟨v,hv,ev⟩ := physical_increment p hr hi
    have E : step (.choose rs (.incrementI (bits w i) a b))=
        .increment rs p (CapArithmeticMachine.start .add1 (bits w i)) := rfl
    exact ⟨v,widen (by unfold price RecipeTourSuccessorChoice.price;omega)
      (join (join H (one E)) hv),ev⟩
  | keepI x =>
    rw [hc] at he
    cases z <;> simp [RecipeTourSuccessorChoice.result] at he
    subst x
    exact ⟨_,widen (by unfold price RecipeTourSuccessorChoice.price;omega) H,rfl⟩
  | wrapI x =>
    have ex : x=bits w i := by
      unfold RecipeTourSuccessorChoice.sourceChoice at hc
      repeat' split at hc
      all_goals simp_all
    subst x
    rw [hc] at he
    cases z <;> simp [RecipeTourSuccessorChoice.result] at he
    rename_i f a
    obtain ⟨v,hv,ev⟩ := RecipeTourWrapMachine.physical_wrap hr hi
    let p : Choice := .wrapI f {a with left := []}
    have E : step (.choose rs (.wrapI f a))=.wrap p (RecipeTourWrapMachine.start rs (bits w i)) := by
      simp only [step,p,he]
    exact ⟨_,widen (by unfold price RecipeTourSuccessorChoice.price RecipeTourWrapMachine.price;omega)
      (join (join H (one E)) (wrap_lift p hv)),
      by simp [result,continuation,ev,value_bits hi']⟩

end Patience.Orders.Query.RecipeTourSuccessorMachine
