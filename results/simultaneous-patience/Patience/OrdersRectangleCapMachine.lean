module
public import Patience.OrdersCapMachine
public import Patience.OrdersRectangleRawSimpleMachine

/-! # Actual raw large-rectangle source through the computed cap
The genuine raw rectangle machine reaches its verified large span
frame. Its live span word is immediately named as cap input. The
other raw owners and unused span data are carried unchanged; no
recomputed numeric span or allocated replacement word is used.
-/
@[expose] public section
namespace Patience.Orders.Query.RectangleCapMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Raw := RectangleRawSimpleMachine.Config
abbrev Dim := RectangleRawSimpleMachine.Dimensions
abbrev Cap := CapMachine.Config

structure Retained where
  past : SpanMachine.Residual
  cutoff : Word
deriving DecidableEq, Repr

def keep (s : RectangleRawSimpleMachine.SpanData) : Retained := ⟨s.past,s.cutoff⟩

inductive Config
  | raw (c : Raw)
  | cap (d : Dim) (i j q : Word) (old : Retained) (c : Cap)
deriving DecidableEq, Repr

abbrev Control := RectangleRawSimpleMachine.Control ⊕ CapMachine.Control

def control : Config → Control
  | .raw c => .inl (RectangleRawSimpleMachine.control c)
  | .cap _ _ _ _ _ c => .inr (CapMachine.control c)

def step : Config → Config
  | .raw c =>
    match c with
    | .large d i j q s => .cap d i j q (keep s) (CapMachine.start s.span)
    | _ => .raw (RectangleRawSimpleMachine.step c)
  | .cap d i j q old c => .cap d i j q old (CapMachine.step c)

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def start (w m n rank q i j : ℕ) : Config :=
  .raw (RectangleRawSimpleMachine.start w m n rank q i j)

def result : Config → Option Word
  | .raw _ => none
  | .cap _ _ _ _ _ c => CapMachine.result c

def Within (n : ℕ) (c z : Config) : Prop := ∃ k≤n, run k c=z

theorem join {n k : ℕ} {c d e : Config} (h : Within n c d) (g : Within k d e) :
    Within (n+k) c e := by
  obtain ⟨i,hi,hc⟩ := h
  obtain ⟨j,hj,hd⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [run_add,hc,hd]⟩

theorem one {c d : Config} (h : step c=d) : Within 1 c d := ⟨1,le_rfl,h⟩

def rawDone (c : Raw) : Prop := ∃ d i j q s, c=.large d i j q s

theorem raw_stable (c : Raw) (h : rawDone c) (n : ℕ) :
    RectangleRawSimpleMachine.run n c=c := by
  obtain ⟨d,i,j,q,s,h⟩ := h
  subst c
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem raw_lift (n : ℕ) (q z : Raw) (e : RectangleRawSimpleMachine.run n q=z) :
    Within n (.raw q) (.raw z) := by
  induction n generalizing q with
  | zero =>
    change q=z at e
    subst z
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    classical
    by_cases hd : rawDone q
    · rw [raw_stable _ hd] at e
      subst z
      exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨k,hk,he⟩ := ih (RectangleRawSimpleMachine.step q) e
      have hs : step (.raw q)=.raw (RectangleRawSimpleMachine.step q) := by
        cases q <;> first | rfl | exact False.elim (hd ⟨_,_,_,_,_,rfl⟩)
      exact ⟨k+1,by omega,by simpa only [run,hs] using he⟩

theorem cap_run (n : ℕ) (d : Dim) (i j q : Word) (s : Retained) (c : Cap) :
    run n (.cap d i j q s c)=.cap d i j q s (CapMachine.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

def price (w : ℕ) := 93*w+355+CapMachine.price (w+5)

theorem large_cap_boundary {w m n rank q i j : ℕ}
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    let T := min m n-rank+1
    ∃ k≤price w, ∃ p s r,
      run k (start w m n rank q i j)=
        .cap (RectangleRawSimpleMachine.dim w m n rank) (bits w i) (bits w j) (bits w q)
          (keep (RectangleRawSimpleMachine.spanData w (min m n) rank)) (.done p s r) ∧
      r.out=bits (w+8) (Query.cap T) := by
  let T := min m n-rank+1
  let sd := RectangleRawSimpleMachine.spanData w (min m n) rank
  let di := RectangleRawSimpleMachine.dim w m n rank
  have hN : min m n<2^w := (min_le_left _ _).trans_lt hm
  have hPow : 2^(w+5)=32*2^w := by rw [pow_add]; omega
  have hPos : 0<2^w := by positivity
  have hT : T<2^(w+5) := by change min m n-rank+1<2^(w+5); omega
  obtain ⟨k,hk,h⟩ := RectangleRawSimpleMachine.raw_large_boundary (q := q) hm hn hk hi hj hL
  obtain ⟨k',hk',e⟩ := raw_lift k _ _ h
  have e0 : step (.raw (.large di (bits w i) (bits w j) (bits w q) sd))=
    .cap di (bits w i) (bits w j) (bits w q) (keep sd) (CapMachine.start (bits (w+5) T)) := rfl
  obtain ⟨n',hn',p,s,r,hh,ho⟩ := CapMachine.exact_cap hT
  have hl : run n' (.cap di (bits w i) (bits w j) (bits w q) (keep sd) (CapMachine.start (bits (w+5) T)))=
    .cap di (bits w i) (bits w j) (bits w q) (keep sd) (.done p s r) := by rw [cap_run,hh]
  have e1 := join (join (show Within (93*w+354) _ _ from ⟨k',hk'.trans hk,e⟩) (one e0))
    (show Within (CapMachine.price (w+5)) _ _ from ⟨n',hn',hl⟩)
  obtain ⟨ticks,ht,ht'⟩ := e1
  exact ⟨ticks,ht,p,s,r,ht',ho⟩

theorem physical_rectangle_cap {w m n rank q i j : ℕ}
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    ∃ ticks≤price w,
      result (run ticks (start w m n rank q i j))=some (bits (w+8) (Query.cap (min m n-rank+1))) := by
  obtain ⟨n,hn,p,s,r,h,hr⟩ := large_cap_boundary (q := q) hm hn hk hi hj hL
  exact ⟨n,hn,by rw [h]; exact congrArg some hr⟩

end Patience.Orders.Query.RectangleCapMachine
