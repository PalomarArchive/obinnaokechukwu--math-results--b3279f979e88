module
public import Patience.OrdersRecipeGridAddressMachine

/-! # Complete physical labelRun for one stored coordinate
Compose the examined prefix, conditional tail and optional grid divider. Each
selected address word is moved from its original owner into the next child;
other occupied banks remain in disjoint parked frames. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeLabelMachine

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Prefix := RecipeLabelPrefixMachine.Config
abbrev Branch := RecipeLabelBranchesMachine.Config
abbrev Grid := RecipeGridAddressMachine.Config

structure Shape where
  order : Word
  square : Word
  padding : Word
deriving DecidableEq, Repr

structure PrefixSaved where
  frame : RecipeLabelPrefixMachine.Save
  subtract : RecipeBinaryPairArithmetic.Result
deriving DecidableEq, Repr

structure BranchSaved where
  padding : Word
  compare : RecipePairConditional.Output
deriving DecidableEq, Repr

inductive Encoded
  | outside | left | grid (x g : Word) | pin (g : Word) | pad (i : Word) | right
deriving DecidableEq, Repr

def encode (w : ℕ) : RawAction → Encoded
  | .outside => .outside
  | .left => .left
  | .grid x g => .grid (bits w x) (bits w g)
  | .pin g => .pin (bits w g)
  | .pad i => .pad (bits w i)
  | .right => .right

inductive Config
  | prefix (s : Shape) (c : Prefix)
  | branch (f : PrefixSaved) (c : Branch)
  | grid (f : PrefixSaved) (g : BranchSaved) (c : Grid)
deriving DecidableEq, Repr

abbrev Control := RecipeLabelPrefixMachine.Control ⊕
  (RecipeLabelBranchesMachine.Control ⊕ RecipeGridAddressMachine.Control)

def control : Config → Control
  | .prefix _ p => .inl (RecipeLabelPrefixMachine.control p)
  | .branch _ p => .inr (.inl (RecipeLabelBranchesMachine.control p))
  | .grid _ _ p => .inr (.inr (RecipeGridAddressMachine.control p))

def step : Config → Config
  | .prefix s (.done f r) =>
      .branch ⟨f,{r with out := []}⟩ (RecipeLabelBranchesMachine.start r.out s.order s.square s.padding)
  | .prefix s c => .prefix s (RecipeLabelPrefixMachine.step c)
  | .branch f (.grid r p z) =>
      .grid f ⟨p,{z with left := []}⟩ (RecipeGridAddressMachine.start z.left r)
  | .branch f c => .branch f (RecipeLabelBranchesMachine.step c)
  | .grid f g c => .grid f g (RecipeGridAddressMachine.step c)

def start (r rr p i : Word) : Config := .prefix ⟨r,rr,p⟩ (RecipeLabelPrefixMachine.start i)

def result : Config → Option Encoded
  | .prefix _ (.out _) => some .outside
  | .prefix _ (.left ..) => some .left
  | .branch _ (.pin _ z) => some (.pin z.left)
  | .branch _ (.pad _ z) => some (.pad z.left)
  | .branch _ (.right ..) => some .right
  | .grid _ _ (.done z) => some (.grid z.row z.group)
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

theorem prefix_lift (s : Shape) {n : ℕ} {x z : Prefix}
    (h : RecipeLabelPrefixMachine.Within n x z) : Within n (.prefix s x) (.prefix s z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.prefix s) RecipeLabelPrefixMachine.run RecipeLabelPrefixMachine.step
    (fun c => ∃ f z, c=.done f z) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨f,z,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)) k x z he)

theorem branch_lift (f : PrefixSaved) {n : ℕ} {x z : Branch}
    (h : RecipeLabelBranchesMachine.Within n x z) : Within n (.branch f x) (.branch f z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.branch f) RecipeLabelBranchesMachine.run RecipeLabelBranchesMachine.step
    (fun c => ∃ r p z, c=.grid r p z) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨r,p,z,rfl⟩; rfl)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)) k x z he)

theorem grid_lift (f : PrefixSaved) (g : BranchSaved) {n : ℕ} {x z : Grid}
    (h : RecipeGridAddressMachine.Within n x z) : Within n (.grid f g x) (.grid f g z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift (.grid f g) RecipeGridAddressMachine.run RecipeGridAddressMachine.step
    (fun _ => False) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ h => h.elim) (fun _ _ => rfl) k x z he)

theorem prefix_handoff (shape : Shape) (c : Prefix) (x : Word)
    (h : RecipeLabelPrefixMachine.result c=some (.offset x)) :
    ∃ f, step (.prefix shape c)=
      .branch f (RecipeLabelBranchesMachine.start x shape.order shape.square shape.padding) := by
  cases c <;> simp [RecipeLabelPrefixMachine.result] at h
  rename_i f d
  subst x
  exact ⟨⟨f,{d with out := []}⟩,rfl⟩

theorem grid_handoff (f : PrefixSaved) (c : Branch) (x r : Word)
    (h : RecipeLabelBranchesMachine.result c=some (.gridInput x r)) :
    ∃ g, step (.branch f c)=.grid f g (RecipeGridAddressMachine.start x r) := by
  cases c <;> simp [RecipeLabelBranchesMachine.result] at h
  rename_i order p d
  obtain ⟨h,h'⟩ := h
  subst x
  subst r
  exact ⟨⟨p,{d with left := []}⟩,rfl⟩

def tailOutput (w : ℕ) : RecipeLabelBranchesMachine.Output → Encoded
  | .gridInput x r =>
    let v := pairAddress w (value x) (value r)
    .grid (bits w v.1.1) (bits w v.1.2)
  | .pin g => .pin g
  | .pad i => .pad i
  | .right => .right

def sourceOutput (w r rr p i : ℕ) : Encoded :=
  match RecipeLabelPrefixMachine.sourcePrefix w i with
  | .outside => .outside
  | .left => .left
  | .offset x => tailOutput w (RecipeLabelBranchesMachine.sourceBranches w (value x) r rr p)

theorem sourceOutput_eq {w r rr p i : ℕ} (hr : r<2^w) (hi : i<2^w) (hw : 2<2^w) :
    sourceOutput w r rr p i=encode w (labelRun w r rr p i).1 := by
  have hOff : (minusW w i 2).1<2^w := by rw [minusW_spec hi hw]; change i-2<2^w; omega
  unfold sourceOutput RecipeLabelPrefixMachine.sourcePrefix labelRun
  by_cases b0 : (conditional w 0 i).1.2
  · simp only [ite_eq_left b0,encode]
  by_cases b1 : (conditional w 1 i).1.2
  · simp only [ite_eq_right b0,ite_eq_left b1,encode]
  simp only [ite_eq_right b0,ite_eq_right b1,value_bits hOff,RecipeLabelBranchesMachine.sourceBranches]
  by_cases bc : !(conditional w (minusW w i 2).1 rr).1.2
  · simp only [ite_eq_left bc,tailOutput,value_bits hOff,value_bits hr,encode]
  simp only [ite_eq_right bc]
  split <;> first | rfl | (split <;> rfl)

def branchPrice (w : ℕ) : ℕ :=
  RecipeLabelBranchesMachine.price w + 1 + RecipeGridAddressMachine.price w

def price (w : ℕ) : ℕ := RecipeLabelPrefixMachine.price w + 1 + branchPrice w

theorem physical_tail (f : PrefixSaved) {w s r rr p : ℕ} (hs : s<2^w) (hr0 : 0<r)
    (hr : r<2^w) (hrr : rr<2^w) (hp : p<2^w) :
    ∃ z, Within (branchPrice w)
      (.branch f (RecipeLabelBranchesMachine.start (bits w s) (bits w r) (bits w rr) (bits w p))) z ∧
      result z=some (tailOutput w (RecipeLabelBranchesMachine.sourceBranches w s r rr p)) := by
  obtain ⟨z,hz,he⟩ := RecipeLabelBranchesMachine.physical_branches hs hr hrr hp
  have H := branch_lift f hz
  let c := conditional w s rr
  by_cases hc : !c.1.2
  · have e : RecipeLabelBranchesMachine.sourceBranches w s r rr p=.gridInput (bits w s) (bits w r) := by
      unfold RecipeLabelBranchesMachine.sourceBranches
      rw [ite_eq_left hc]
    rw [e] at he ⊢
    obtain ⟨g,hg⟩ := grid_handoff f z _ _ he
    have H' := join (join H (one hg)) (grid_lift f g (RecipeGridAddressMachine.physical_grid hs hr0 hr))
    refine ⟨_,H',?_⟩
    simp only [result,tailOutput,value_bits hs,value_bits hr,pairAddress_spec hs hr0 hr]
  · let h := conditional w c.1.1 r
    by_cases hpin : !h.1.2
    · have e : RecipeLabelBranchesMachine.sourceBranches w s r rr p=.pin (bits w c.1.1) := by
        unfold RecipeLabelBranchesMachine.sourceBranches
        rw [ite_eq_right hc,ite_eq_left hpin]
      rw [e] at he ⊢
      refine ⟨_,widen (by unfold branchPrice;omega) H,?_⟩
      cases z <;> simp [RecipeLabelBranchesMachine.result] at he
      simpa only [result,tailOutput,Option.some.injEq,Encoded.pin.injEq] using he
    · let t := conditional w h.1.1 p
      by_cases hpad : !t.1.2
      · have e : RecipeLabelBranchesMachine.sourceBranches w s r rr p=.pad (bits w h.1.1) := by
          unfold RecipeLabelBranchesMachine.sourceBranches
          rw [ite_eq_right hc,ite_eq_right hpin,ite_eq_left hpad]
        rw [e] at he ⊢
        refine ⟨_,widen (by unfold branchPrice;omega) H,?_⟩
        cases z <;> simp [RecipeLabelBranchesMachine.result] at he
        simpa only [result,tailOutput,Option.some.injEq,Encoded.pad.injEq] using he
      · have e : RecipeLabelBranchesMachine.sourceBranches w s r rr p=.right := by
          unfold RecipeLabelBranchesMachine.sourceBranches
          rw [ite_eq_right hc,ite_eq_right hpin,ite_eq_right hpad]
        rw [e] at he ⊢
        refine ⟨_,widen (by unfold branchPrice;omega) H,?_⟩
        cases z <;> simp [RecipeLabelBranchesMachine.result] at he
        rfl

theorem physical_labelRun {w r rr p i : ℕ} (hr0 : 0<r) (hr : r<2^w) (hrr : rr<2^w)
    (hp : p<2^w) (hi : i<2^w) (hw : 2<2^w) :
    ∃ z, Within (price w) (start (bits w r) (bits w rr) (bits w p) (bits w i)) z ∧
      result z=some (encode w (labelRun w r rr p i).1) := by
  rw [←sourceOutput_eq hr hi hw]
  obtain ⟨z,hz,he⟩ := RecipeLabelPrefixMachine.physical_prefix hi hw
  let s : Shape := ⟨bits w r,bits w rr,bits w p⟩
  have H := prefix_lift s hz
  have hOff : (minusW w i 2).1<2^w := by rw [minusW_spec hi hw]; change i-2<2^w; omega
  unfold sourceOutput
  cases hc : RecipeLabelPrefixMachine.sourcePrefix w i with
  | outside =>
    rw [hc] at he
    refine ⟨_,widen (by unfold price;omega) H,?_⟩
    cases z <;> simp [RecipeLabelPrefixMachine.result] at he
    rfl
  | left =>
    rw [hc] at he
    refine ⟨_,widen (by unfold price;omega) H,?_⟩
    cases z <;> simp [RecipeLabelPrefixMachine.result] at he
    rfl
  | offset x =>
    have e : x=bits w (minusW w i 2).1 := by
      unfold RecipeLabelPrefixMachine.sourcePrefix at hc
      split at hc <;> try contradiction
      split at hc <;> simp_all only [RecipeLabelPrefixMachine.Prefix.offset.injEq,reduceCtorEq]
    subst x
    rw [hc] at he
    obtain ⟨f,hf⟩ := prefix_handoff s z _ he
    obtain ⟨y,hy,hr'⟩ := physical_tail f hOff hr0 hr hrr hp
    refine ⟨y,join (join H (one hf)) hy,?_⟩
    simpa only [value_bits hOff] using hr'

end Patience.Orders.Query.RecipeLabelMachine
