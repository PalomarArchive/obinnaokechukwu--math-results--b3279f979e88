module
public import Patience.OrdersRecipeTourFirstReadMachine

/-! # Exact physical mainReadRun
The group equality short-circuits the empty transcript. Otherwise three counted
copies preserve the groups for the original successor and both column calls.
Two named record banks retain row/column outputs, not an atomic list copy. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeTourMainReadMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev E := RecipeTourEqualityMachine.Config
abbrev S := RecipeTourSuccessorMachine.Config
abbrev C := RecipeTourColumnMachine.Config
abbrev W := SpanWordTransformMachine.Config
abbrev Read := RecipeTourFirstReadMachine.Read

structure Base where
  rowU : Word
  rowV : Word
  order : Word
deriving DecidableEq, Repr

structure Trials where
  first : Word
  second : Word
deriving DecidableEq, Repr

structure Kept where
  u : Word
  v : Word
  leftGroup : Word
  rightGroup : Word
  rightIndex : Word
  trials : Trials
deriving DecidableEq, Repr

structure KeepRight where
  v : Word
  group : Word
  index : Word
  trials : Trials
deriving DecidableEq, Repr

inductive Config
  | compare (b : Base) (c : E)
  | copyG (b : Base) (h : Word) (t : Trials) (c : W)
  | copyG2 (b : Base) (g h : Word) (t : Trials) (c : W)
  | copyH (b : Base) (g g2 g3 : Word) (t : Trials) (c : W)
  | successor (k : Kept) (s : S)
  | left (u : Word) (k : KeepRight) (s : S) (c : C)
  | right (a : Read) (v : Word) (t : Trials) (s : S) (c₀ c : C)
  | equal (b : Base) (e : RecipeTourEqualityMachine.Output)
  | absent (k : Kept) (s : S)
deriving DecidableEq, Repr

abbrev Control := RecipeTourEqualityMachine.Control ⊕
  ((Fin 3 × SpanWordTransformMachine.Phase) ⊕ (RecipeTourSuccessorMachine.Control ⊕
  ((Fin 2 × RecipeTourColumnMachine.Control) ⊕ Bool)))

def control : Config → Control
  | .compare _ c => .inl (RecipeTourEqualityMachine.control c)
  | .copyG _ _ _ c => .inr (.inl (0,c.pc))
  | .copyG2 _ _ _ _ c => .inr (.inl (1,c.pc))
  | .copyH _ _ _ _ _ c => .inr (.inl (2,c.pc))
  | .successor _ c => .inr (.inr (.inl (RecipeTourSuccessorMachine.control c)))
  | .left _ _ _ c => .inr (.inr (.inr (.inl (0,RecipeTourColumnMachine.control c))))
  | .right _ _ _ _ _ c => .inr (.inr (.inr (.inl (1,RecipeTourColumnMachine.control c))))
  | .equal .. => .inr (.inr (.inr (.inr false)))
  | .absent .. => .inr (.inr (.inr (.inr true)))

def copy (x : Word) : W := SpanWordTransformMachine.start (.mask true) x

/-- Move the returned column word out of its unique owner. -/
def takeColumn : C → Option (Word × C)
  | .keep f => some (f.left,.keep {f with left := []})
  | .done f d => some (d.out,.done f {d with out := []})
  | _ => none

/-- Extract the optional successor word, clearing whichever terminal bank owns
it. No value is read from an absent terminal. -/
def takeWrap : RecipeTourWrapMachine.Config → Option (Word × RecipeTourWrapMachine.Config)
  | .keep f g => some (g.left,.keep f {g with left := []})
  | .done f g z => some (z,.done f g [])
  | _ => none

def takeSuccessor : S → Option (Option Word × S)
  | .choose r (.keepI f z) => some (some z.left,.choose r (.keepI f {z with left := []}))
  | .wrap p w => (takeWrap w).map (fun (a,b) => (some a,.wrap p b))
  | .done p d z => if z.equal then some (none,.done p d z)
    else some (some z.left,.done p d {z with left := []})
  | _ => none

def step : Config → Config
  | .compare b (.done e) => if e.equal then .equal b e
    else .copyG b e.right ⟨e.firstTrial,e.secondTrial⟩ (copy e.left)
  | .compare b c => .compare b (RecipeTourEqualityMachine.step c)
  | .copyG b h t ⟨.done,g,[],[],x⟩ => .copyG2 b g h t (copy x)
  | .copyG b h t c => .copyG b h t (SpanWordTransformMachine.step c)
  | .copyG2 b g h t ⟨.done,x,[],[],y⟩ => .copyH b g x y t (copy h)
  | .copyG2 b g h t c => .copyG2 b g h t (SpanWordTransformMachine.step c)
  | .copyH b g g2 g3 t ⟨.done,h,[],[],x⟩ =>
      .successor ⟨b.rowU,b.rowV,g,h,g2,t⟩ (RecipeTourSuccessorMachine.start b.order x g3)
  | .copyH b g g2 g3 t c => .copyH b g g2 g3 t (SpanWordTransformMachine.step c)
  | .successor k s =>
    match takeSuccessor s with
    | none => .successor k (RecipeTourSuccessorMachine.step s)
    | some (none,q) => .absent k q
    | some (some n,q) => .left k.u ⟨k.v,k.rightGroup,k.rightIndex,k.trials⟩ q
        (RecipeTourColumnMachine.start k.leftGroup n)
  | .left u k s c =>
    match takeColumn c with
    | none => .left u k s (RecipeTourColumnMachine.step c)
    | some (a,c₀) => .right ⟨u,a⟩ k.v k.trials s c₀ (RecipeTourColumnMachine.start k.group k.index)
  | .right a v t s c₀ c => .right a v t s c₀ (RecipeTourColumnMachine.step c)
  | q => q

def start (r u g v h : Word) : Config := .compare ⟨u,v,r⟩ (RecipeTourEqualityMachine.start g h)

def result : Config → Option (List Read)
  | .equal .. | .absent .. => some []
  | .right a v _ _ _ c => (RecipeTourColumnMachine.result c).map (fun b => [a,⟨v,b⟩])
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

theorem eq_lift (b : Base) {n : ℕ} {x z : E}
    (h : RecipeTourEqualityMachine.Within n x z) : Within n (.compare b x) (.compare b z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.compare b) RecipeTourEqualityMachine.run RecipeTourEqualityMachine.step
    (fun c => ∃ z, c=.done z) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨z,rfl⟩;rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)) k x z he)

theorem copy_lift (f : W → Config)
    (drive : ∀ c, (¬∃ t a, c=⟨.done,t,[],[],a⟩) → step (f c)=f (SpanWordTransformMachine.step c))
    {n : ℕ} {x z : W} (h : SpanWordTransformMachine.run n x=z) : Within n (f x) (f z) :=
  lift f SpanWordTransformMachine.run SpanWordTransformMachine.step
    (fun c => ∃ t a, c=⟨.done,t,[],[],a⟩) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨t,a,rfl⟩;rfl) drive n x z h

theorem takeColumn_result (c : C) :
    (takeColumn c).map Prod.fst=RecipeTourColumnMachine.result c := by cases c <;> rfl

theorem takeWrap_result (c : RecipeTourWrapMachine.Config) :
    (takeWrap c).map Prod.fst=RecipeTourWrapMachine.result c := by cases c <;> rfl

theorem takeSuccessor_result (c : S) :
    (takeSuccessor c).map Prod.fst=RecipeTourSuccessorMachine.result c := by
  cases c <;> try rfl
  · rename_i r q
    cases q <;> rfl
  · rename_i p q
    cases q <;> rfl
  · rename_i p d z
    by_cases h : z.equal <;> simp [takeSuccessor,RecipeTourSuccessorMachine.result,h]

theorem successor_still (c : S) (h : (takeSuccessor c).isSome=true) :
    RecipeTourSuccessorMachine.step c=c := by
  cases c <;> simp [takeSuccessor] at h
  · rename_i r q
    cases q <;> simp at h
    rfl
  · rename_i p q
    cases q <;> simp [takeWrap] at h
    all_goals rfl
  · rfl

theorem succ_lift (k : Kept) {n : ℕ} {x z : S}
    (h : RecipeTourSuccessorMachine.Within n x z) : Within n (.successor k x) (.successor k z) := by
  obtain ⟨v,hv,he⟩ := h
  exact widen hv (lift (.successor k) RecipeTourSuccessorMachine.run RecipeTourSuccessorMachine.step
    (fun c => (takeSuccessor c).isSome=true) (fun _ => rfl) (fun _ _ => rfl) successor_still
    (by intro c hc; cases a : takeSuccessor c with
        | none => simp [step,a]
        | some q => simp [a] at hc) v x z he)

theorem col_lift (u : Word) (k : KeepRight) (s : S) {n : ℕ} {x z : C}
    (h : RecipeTourColumnMachine.Within n x z) : Within n (.left u k s x) (.left u k s z) := by
  obtain ⟨v,hv,he⟩ := h
  exact widen hv (lift (.left u k s) RecipeTourColumnMachine.run RecipeTourColumnMachine.step
    (fun c => (takeColumn c).isSome=true) (fun _ => rfl) (fun _ _ => rfl)
    (by intro c hc; cases c <;> first | rfl | simp [takeColumn] at hc)
    (by intro c hc; cases a : takeColumn c with
        | none => simp [step,a]
        | some q => simp [a] at hc) v x z he)

theorem right_lift (a : Read) (v : Word) (t : Trials) (s : S) (c₀ : C) {n : ℕ} {x z : C}
    (h : RecipeTourColumnMachine.Within n x z) : Within n (.right a v t s c₀ x) (.right a v t s c₀ z) := by
  obtain ⟨u,hu,he⟩ := h
  exact widen hu (lift (.right a v t s c₀) RecipeTourColumnMachine.run RecipeTourColumnMachine.step
    (fun _ => False) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ h => h.elim) (fun _ _ => rfl) u x z he)

theorem successor_handoff (s : S) (x : Option Word) (h : RecipeTourSuccessorMachine.result s=some x) :
    ∃ v, takeSuccessor s=some (x,v) := by
  have e := takeSuccessor_result s
  rw [h] at e
  cases ht : takeSuccessor s with
  | none => simp [ht] at e
  | some p =>
    obtain ⟨x',v⟩ := p
    simp only [ht,Option.map_some,Option.some.injEq] at e
    subst x'
    exact ⟨v,rfl⟩

theorem column_handoff (s : C) (x : Word) (h : RecipeTourColumnMachine.result s=some x) :
    ∃ v, takeColumn s=some (x,v) := by
  have e := takeColumn_result s
  rw [h] at e
  cases ht : takeColumn s with
  | none => simp [ht] at e
  | some p =>
    obtain ⟨x',v⟩ := p
    simp only [ht,Option.map_some,Option.some.injEq] at e
    subst x'
    exact ⟨v,rfl⟩

def price (w : ℕ) : ℕ := 302*w+167

theorem physical_copies (b : Base) (gs hs : Word) (t : Trials) (eq : hs.length=gs.length) :
    Within (3*SpanWordTransformMachine.price gs.length+3)
      (.copyG b hs t (copy gs))
      (.successor ⟨b.rowU,b.rowV,gs,hs,gs,t⟩ (RecipeTourSuccessorMachine.start b.order hs gs)) := by
  have mg := SpanWordTransformMachine.mask_input true gs
  have mh := SpanWordTransformMachine.mask_input true hs
  simp only [ite_true] at mg mh
  rw [eq] at mh
  have H0 := copy_lift (.copyG b hs t) (by
    intro c hc; rcases c with ⟨p,a,b,o,z⟩
    cases p <;> try rfl
    cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) mg
  have H1 := copy_lift (.copyG2 b gs hs t) (by
    intro c hc; rcases c with ⟨p,a,b,o,z⟩
    cases p <;> try rfl
    cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) mg
  have H2 := copy_lift (.copyH b gs gs gs t) (by
    intro c hc; rcases c with ⟨p,a,b,o,z⟩
    cases p <;> try rfl
    cases b <;> cases o <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) mh
  have E0 : step (.copyG b hs t ⟨.done,gs,[],[],gs⟩)=.copyG2 b gs hs t (copy gs) := rfl
  have E1 : step (.copyG2 b gs hs t ⟨.done,gs,[],[],gs⟩)=.copyH b gs gs gs t (copy hs) := rfl
  have E2 : step (.copyH b gs gs gs t ⟨.done,hs,[],[],hs⟩)=
      .successor ⟨b.rowU,b.rowV,gs,hs,gs,t⟩ (RecipeTourSuccessorMachine.start b.order hs gs) := rfl
  exact widen (by omega) (join (join (join (join (join H0 (one E0)) H1) (one E1)) H2) (one E2))


theorem physical_mainRead {w r u g v h : ℕ} (hr : r<2^w) (hg : g<r) (hh : h<r) :
    ∃ z, Within (price w) (start (bits w r) (bits w u) (bits w g) (bits w v) (bits w h)) z ∧
      result z=some ((mainReadRun w r u g v h).1.map (RecipeTourFirstReadMachine.encode w)) := by
  let rs := bits w r
  let us := bits w u
  let vs := bits w v
  let gs := bits w g
  let hs := bits w h
  let b : Base := ⟨us,vs,rs⟩
  let g' := conditional w g h
  let h' := conditional w h g
  let e := eqRun w g h
  let a : RecipeTourEqualityMachine.Output := ⟨gs,hs,bits w g'.1.1,bits w h'.1.1,e.1⟩
  let t : Trials := ⟨a.firstTrial,a.secondTrial⟩
  let k : Kept := ⟨us,vs,gs,hs,gs,t⟩
  let k' : KeepRight := ⟨vs,hs,gs,t⟩
  have hgg : g<2^w := hg.trans hr
  have hhh : h<2^w := hh.trans hr
  have hgp : g+1<2^w := by omega
  have hhp : h+1<2^w := by omega
  have H0 := eq_lift b (RecipeTourEqualityMachine.physical_equality hgg hhh)
  by_cases he : e.1
  · have E0 : step (.compare b (.done a))=.equal b a := by simp [step,a,he]
    refine ⟨_,widen (by unfold price RecipeTourEqualityMachine.price;omega) (join H0 (one E0)),?_⟩
    simp only [e] at he
    simp [result,mainReadRun,he]
  · have E0 : step (.compare b (.done a))=.copyG b hs t (copy gs) := by simp [step,a,he,t]
    have H1 : Within (3*SpanWordTransformMachine.price w+3) (.copyG b hs t (copy gs))
        (.successor k (RecipeTourSuccessorMachine.start rs hs gs)) := by
      have H := physical_copies b gs hs t (by simp [gs,hs,bits_length])
      simp only [gs,bits_length] at H
      exact H
    obtain ⟨q,hq,eq⟩ := RecipeTourSuccessorMachine.physical_successor hr hhp hgp
    have H2 := join (join (join H0 (one E0)) H1) (succ_lift k hq)
    cases hn : (successorRun w r h g).1 with
    | none =>
      rw [hn,Option.map_none] at eq
      obtain ⟨p,ep⟩ := successor_handoff q none eq
      have E1 : step (.successor k q)=.absent k p := by simp [step,ep]
      refine ⟨_,widen (by unfold price RecipeTourEqualityMachine.price SpanWordTransformMachine.price RecipeTourSuccessorMachine.price;omega) (join H2 (one E1)),?_⟩
      simp only [e] at he
      simp [result,mainReadRun,he,hn]
    | some n =>
      rw [hn,Option.map_some] at eq
      obtain ⟨p,ep⟩ := successor_handoff q (some (bits w n)) eq
      have E1 : step (.successor k q)=.left us k' p (RecipeTourColumnMachine.start gs (bits w n)) := by
        simp [step,ep,k,k']
      have hneq : h≠g := by
        intro hEq
        apply he
        rw [show e=eqRun w g h from rfl,eqRun_spec hgg hhh]
        simp [hEq]
      have hnext : Patience.Tour.successorTarget r h g=some n :=
        (successorRun_spec hr hhp hgp).1.symm.trans hn
      have hnr : n<r := (Patience.Tour.valid_successor ⟨hh,hg,hneq⟩ hnext).2.1
      have hnp : n+1<2^w := by omega
      obtain ⟨x,hx,ex⟩ := RecipeTourColumnMachine.physical_column hgg hnp
      let col := (columnRun w g n).1
      obtain ⟨c₀,ec₀⟩ := column_handoff x (bits w col) ex
      have E2 : step (.left us k' p x)=
          .right ⟨us,bits w col⟩ vs t p c₀ (RecipeTourColumnMachine.start hs gs) := by
        simp [step,ec₀,k']
      obtain ⟨y,hy,ey⟩ := RecipeTourColumnMachine.physical_column hhh hgp
      have H3 := join (join (join (join H2 (one E1)) (col_lift us k' p hx)) (one E2))
        (right_lift ⟨us,bits w col⟩ vs t p c₀ hy)
      refine ⟨_,widen (by unfold price RecipeTourEqualityMachine.price SpanWordTransformMachine.price RecipeTourSuccessorMachine.price RecipeTourColumnMachine.price;omega) H3,?_⟩
      simp only [e] at he
      simp [result,ey,mainReadRun,he,hn,RecipeTourFirstReadMachine.encode,us,vs,col]

end Patience.Orders.Query.RecipeTourMainReadMachine
