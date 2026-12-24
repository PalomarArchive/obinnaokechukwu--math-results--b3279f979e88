module
public import Patience.OrdersRectanglePreparedGeometryHandoff

/-! # Original fallback in the same raw preparation driver
The identical top prepared driver also reaches every original outside and
small-square fallback. Arithmetic, coordinate comparisons and quantum wiring
are the original physical steps. Extract the word from its old owner in one
finite transition. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePreparedFallback

open Patience.Orders.Binary
abbrev Word := List Bool
abbrev Raw := RectanglePreparedTensorMachine.Config
abbrev Simple := RectangleRawSimpleMachine.Config
abbrev Fallback := RectangleFallbackMachine.Config

def embed (exp : List Unit) (c : Simple) : Raw :=
  .raw (.raw (.raw (.raw (.raw exp (.cap (.raw c))))))

theorem start_embeds (exp : List Unit) (u m n rank q i j : ℕ) :
    RectanglePreparedTensorMachine.start exp u m n rank q i j=
      embed exp (RectangleRawSimpleMachine.start u m n rank q i j) := rfl

theorem embed_runs (exp : List Unit) {n : ℕ} {x z : Simple}
    (h : RectangleRawSimpleMachine.run n x=z) :
    RectanglePreparedTensorMachine.Within n (embed exp x) (embed exp z) := by
  obtain ⟨a,ha,e⟩ := RectangleCapMachine.raw_lift n _ _ h
  obtain ⟨b,hb,e⟩ := RectangleRecipeInputMachine.cap_lift a _ _ e
  obtain ⟨c,hc,e⟩ := RectangleLevelMachine.raw_lift exp b _ _ e
  obtain ⟨d,hd,e⟩ := RectangleStockDepthMachine.raw_lift c _ _ e
  obtain ⟨f,hf,e⟩ := RectangleStockInitMachine.raw_lift d _ _ e
  obtain ⟨g,hg,e⟩ := RectangleGreedyTraceMachine.raw_lift f _ _ e
  obtain ⟨k,hk,e⟩ := RectanglePreparedTensorMachine.raw_lift g _ _ e
  exact ⟨k,by omega,e⟩

def takeSimple : Simple → Option (Word × Simple)
  | .fallback p s (.doneValue a b q) => some (q,.fallback p s (.doneValue a b []))
  | .fallback p s (.doneMask a b q r) => some (r,.fallback p s (.doneMask a b q []))
  | _ => none

def takeRaw : Raw → Option (Word × Raw)
  | .raw (.raw (.raw (.raw (.raw exp (.cap (.raw c)))))) =>
      (takeSimple c).map (fun (value,other) => (value,embed exp other))
  | _ => none

theorem take_simple_result (c : Simple) :
    (takeSimple c).map Prod.fst=RectangleRawSimpleMachine.result c := by
  cases c <;> try rfl
  rename_i p s f
  cases f <;> rfl

theorem take_fallback (exp : List Unit) (c : Simple) (x : Word)
    (h : RectangleRawSimpleMachine.result c=some x) :
    ∃ z, takeRaw (embed exp c)=some (x,z) := by
  have e := take_simple_result c
  rw [h] at e
  cases t : takeSimple c with
  | none => simp [t] at e
  | some p =>
    obtain ⟨y,z⟩ := p
    simp only [t,Option.map_some,Option.some.injEq] at e
    subst y
    exact ⟨embed exp z,by simp [embed,takeRaw,t]⟩

theorem simple_still (c : Simple) (o : Word) (z : Simple) (h : takeSimple c=some (o,z)) :
    RectangleRawSimpleMachine.step c=c := by
  cases c <;> simp [takeSimple] at h
  rename_i p s f
  cases f <;> simp at h <;> rfl

theorem fallback_still (exp : List Unit) (c : Simple) (o : Word) (z : Simple) (h : takeSimple c=some (o,z)) :
    RectanglePreparedTensorMachine.step (embed exp c)=embed exp c := by
  cases c <;> simp [takeSimple] at h
  rename_i p s f
  cases f <;> simp at h <;> rfl

def price (u : ℕ) : ℕ := 116*u+367

theorem physical_shared_fallback {A u m n rank q i j : ℕ} (exp : List Unit)
    (hm : m<2^u) (hn : n<2^u) (hk : rank<2^u)
    (hi : i<2^u) (hj : j<2^u)
    (hr : ¬i<min m n ∨ ¬j<min m n ∨ ¬23≤min m n-rank+1) :
    ∃ k≤price u, ∃ s p,
      RectanglePreparedTensorMachine.run k (RectanglePreparedTensorMachine.start exp u m n rank q i j)=s ∧
      takeRaw s=some (bits u (rectPayoff A m n rank q i j),p) := by
  obtain ⟨k,hk',he⟩ := RectangleRawSimpleMachine.raw_simple_payoff (A:=A) (q:=q) hm hn hk hi hj hr
  let z := RectangleRawSimpleMachine.run k (RectangleRawSimpleMachine.start u m n rank q i j)
  obtain ⟨a,ha,e⟩ := embed_runs exp (show RectangleRawSimpleMachine.run k _=z from rfl)
  obtain ⟨p,hp⟩ := take_fallback exp z _ he
  exact ⟨a,ha.trans hk',_,p,e,hp⟩

end Patience.Orders.Query.RectanglePreparedFallback
