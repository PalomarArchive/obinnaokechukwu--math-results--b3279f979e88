module
public import Patience.OrdersRecipeActionCopyMachine

/-! # Physical prepared typed game payoff
Two physically copied original labels give separate owners to the source
trace and final payoff. The actual ordered oracle receipt enters the original
scoring machine in one finite handoff. The factor tape is assumed already
prepared, and typed labels already decoded. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePreparedTypedGame

open Patience.Orders.Binary Patience.TourOracle Patience.TourBorder
abbrev Word := List Bool
abbrev Action := RecipeLabelMachine.Encoded
abbrev Copy := RecipeActionCopyMachine.Config
abbrev Output := RecipePreparedReadController.Spent
abbrev Term := RecipeTourTermScoreMachine.Config

inductive CopyPair
  | copyLeft (y : Action) (c : Copy)
  | copyRight (leftRead leftScore : Action) (c : Copy)
  | done (leftRead rightRead leftScore rightScore : Action)
deriving DecidableEq, Repr

abbrev Control := ((Fin 2 × RecipeActionCopyMachine.Control) ⊕ Unit)

def copyControl : CopyPair → Control
  | .copyLeft _ c => .inl (0,RecipeActionCopyMachine.control c)
  | .copyRight _ _ c => .inl (1,RecipeActionCopyMachine.control c)
  | .done .. => .inr ()

def step : CopyPair → CopyPair
  | .copyLeft y (.done a b) => .copyRight a b (RecipeActionCopyMachine.start y)
  | .copyLeft y c => .copyLeft y (RecipeActionCopyMachine.step c)
  | .copyRight a b (.done x y) => .done a x b y
  | .copyRight a b c => .copyRight a b (RecipeActionCopyMachine.step c)
  | q => q

def copyStart (x y : Action) : CopyPair := .copyLeft y (RecipeActionCopyMachine.start x)

def run : ℕ → CopyPair → CopyPair
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : CopyPair) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def Within (n : ℕ) (c z : CopyPair) : Prop := ∃ k≤n, run k c=z

theorem join {n k : ℕ} {c d e : CopyPair} (h : Within n c d) (g : Within k d e) :
    Within (n+k) c e := by
  obtain ⟨i,hi,hc⟩ := h
  obtain ⟨j,hj,hd⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [run_add,hc,hd]⟩

theorem one {c d : CopyPair} (h : step c=d) : Within 1 c d := ⟨1,le_rfl,h⟩

theorem lift {C : Type} (f : C → CopyPair) (r : ℕ → C → C) (s : C → C) (stop : C → Prop)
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

theorem widen {n m : ℕ} {a z : CopyPair} (hn : n≤m) (h : Within n a z) : Within m a z := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk.trans hn,he⟩

theorem pair_lift (f : Copy → CopyPair)
    (drive : ∀ c, (¬∃ a b, c=.done a b) → step (f c)=f (RecipeActionCopyMachine.step c))
    {n : ℕ} {x z : Copy} (h : RecipeActionCopyMachine.Within n x z) : Within n (f x) (f z) := by
  obtain ⟨k,hk,he⟩ := h
  exact widen hk (lift f RecipeActionCopyMachine.run RecipeActionCopyMachine.step
    (fun c => ∃ a b, c=.done a b) (fun _ => rfl) (fun _ _ => rfl) (by rintro c ⟨a,b,rfl⟩;rfl)
    drive k x z he)

def copyPrice (u : ℕ) : ℕ := 2*RecipeActionCopyMachine.price u+2

theorem physical_action_pair (u : ℕ) (x y : RawAction) :
    let a := RecipeLabelMachine.encode u x
    let b := RecipeLabelMachine.encode u y
    Within (copyPrice u) (copyStart a b) (.done a b a b) := by
  let a := RecipeLabelMachine.encode u x
  let b := RecipeLabelMachine.encode u y
  have H0 := pair_lift (.copyLeft b)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩))
    (RecipeActionCopyMachine.physical_copy u x)
  have E0 : step (.copyLeft b (.done a a))=.copyRight a a (RecipeActionCopyMachine.start b) := rfl
  have H1 := pair_lift (.copyRight a a)
    (by intro c hc; cases c <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩))
    (RecipeActionCopyMachine.physical_copy u y)
  have E1 : step (.copyRight a a (.done b b))=.done a b a b := rfl
  exact widen (by unfold copyPrice;omega) (join (join (join H0 (one E0)) H1) (one E1))

inductive ScoreHandoff
  | ready (q : Word) (x y : Action) (r : RecipePreparedReadController.State)
  | busy (template : Word) (unused : PreparedTapeCopiesMachine.Banks) (scoring : Term)
deriving DecidableEq, Repr

def stepScore : ScoreHandoff → ScoreHandoff
  | .ready q x y (.done z a p) => .busy z p (RecipeTourTermScoreMachine.start q x y a)
  | q => q

theorem actionFits {u k p : ℕ} (hr : k+1<2^u) (hp : p≤2^u) (x : TourAction k p) :
    RecipeTourBodyScoreMachine.fits u (rawAction x) := by
  rcases x with _|⟨⟨⟩⟩|⟨(((i|j)|d)|⟨⟩)⟩ <;> try trivial
  · exact ⟨i.1.isLt.trans hr,i.2.isLt.trans hr⟩
  · exact j.isLt.trans hr
  · exact d.isLt.trans_le hp

def price (u w : ℕ) (fs : List Factor) : ℕ :=
  copyPrice u+RecipeTypedOracleTranscript.price u w fs+1+RecipeTourTermScoreMachine.price u

structure Executed (u w : ℕ) (fs : List Factor) (z : Word) (r q : ℕ) (x y : RawAction)
    (xs : List Address) (p : Word) (n : ℕ) : Prop where
  stages : ∃ nc nt ns : ℕ, ∃ rs : Output, ∃ s : Term,
    nc≤copyPrice u ∧
    run nc (copyStart (RecipeLabelMachine.encode u x) (RecipeLabelMachine.encode u y))=
      .done (RecipeLabelMachine.encode u x) (RecipeLabelMachine.encode u y)
        (RecipeLabelMachine.encode u x) (RecipeLabelMachine.encode u y) ∧
    nt≤RecipeTypedOracleTranscript.price u w fs ∧
    RecipeTypedOracleTranscript.Executed u w fs z r x y xs rs nt ∧
    ns≤RecipeTourTermScoreMachine.price u ∧
    let unused := RecipePreparedReadController.unused w xs.length fs
    let a := RecipeLabelMachine.encode u x
    let b := RecipeLabelMachine.encode u y
    stepScore (.ready (bits u q) a b (.done z rs unused))=
      .busy z unused (RecipeTourTermScoreMachine.start (bits u q) a b rs) ∧
    RecipeTourTermScoreMachine.run ns (RecipeTourTermScoreMachine.start (bits u q) a b rs)=s ∧
    RecipeTourTermScoreMachine.result s=some p ∧ n=nc+nt+1+ns

theorem physical_game {u w k p q : ℕ} (hu : 3<2^u) (hw : 3<2^w) (hk : 2≤k)
    (hr : k+1<2^u) (hq : q<2^u) (hp : p≤2^u) (fs : List Factor) (hF : width fs<2^w)
    (hW : width fs=k+1) (z : Word) (hz : z.length=w) (x y : TourAction k p) :
    ∃ t≤price u w fs, Executed u w fs z (k+1) q (rawAction x) (rawAction y) (trace x y)
      (bits u (entry (oracle fs) q x y)) t := by
  obtain ⟨nc,hnc,hcopies⟩ := physical_action_pair u (rawAction x) (rawAction y)
  obtain ⟨nt,hnt,s,hs,hs'⟩ := RecipeTypedOracleTranscript.physical_typed_oracle hu hw hk hr fs hF hW z hz x y
  have h1 : 1<2^u := by omega
  obtain ⟨t,⟨ns,hns,he⟩,ht⟩ :=
    RecipeTourTermScoreMachine.physical_termRun (rawAction x) (rawAction y) s hq h1
      (actionFits hr hp x) (actionFits hr hp y)
  rw [hs',(termRun_spec (oracle fs) q h1 hq hr hp x y).1] at ht
  refine ⟨nc+nt+1+ns,?_,⟨nc,nt,ns,s,t,hnc,hcopies,hnt,hs,hns,rfl,he,ht,rfl⟩⟩
  unfold price
  omega

end Patience.Orders.Query.RecipePreparedTypedGame
