module
public import Patience.OrdersRectangleFallbackMachine

/-! # Actual raw rectangle branches through the large-span boundary
The first comparison chooses a physical bank. An outside flag
launches the simple payoff immediately; two inside flags enter the
real span operation. Only an actual large flag reaches the large
boundary, carrying its exact width-extended span for the next source
operation. No source rank or original operand is discarded.
-/
@[expose] public section
namespace Patience.Orders.Query.RectangleRawSimpleMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Front := RectangleFrontMachine.Config
abbrev Span := SpanMachine.Config
abbrev Fallback := RectangleFallbackMachine.Config

structure Dimensions where
  rows : Word
  columns : Word
  rank : Word
deriving DecidableEq, Repr

structure SpanFrame where
  useColumns : Bool
  otherDimension : Word
  i : Word
  j : Word
  q : Word
deriving DecidableEq, Repr

structure SpanData where
  past : SpanMachine.Residual
  span : Word
  cutoff : Word
deriving DecidableEq, Repr

def restoreDimensions (c : SpanFrame) (own : SpanMachine.Operands) : Dimensions :=
  if c.useColumns then ⟨c.otherDimension,own.size,own.rank⟩
  else ⟨own.size,c.otherDimension,own.rank⟩

inductive Config
  | front (rank q : Word) (c : Front)
  | span (park : SpanFrame) (c : Span)
  | fallback (d : Dimensions) (span : Option SpanData) (c : Fallback)
  | large (d : Dimensions) (i j q : Word) (span : SpanData)
deriving DecidableEq, Repr

abbrev Control := RectangleFrontMachine.Control ⊕ ((Bool × SpanMachine.Control) ⊕
  (RectangleFallbackMachine.Control ⊕ Unit))

def control : Config → Control
  | .front _ _ c => .inl (RectangleFrontMachine.control c)
  | .span p c => .inr (.inl (p.useColumns,SpanMachine.control c))
  | .fallback _ _ c => .inr (.inr (.inl (RectangleFallbackMachine.control c)))
  | .large .. => .inr (.inr (.inr ()))

def step : Config → Config
  | .front rank q c =>
    match c with
    | ⟨.done b i j,m,n,x,y,.left false,[],[]⟩ =>
      if i then
        if j then .span ⟨b,if b then m else n,x,y,q⟩ (SpanMachine.start (if b then n else m) rank)
        else .fallback ⟨m,n,rank⟩ none (.start .value x y q)
      else .fallback ⟨m,n,rank⟩ none (.start .zero x y q)
    | _ => .front rank q (RectangleFrontMachine.step c)
  | .span park c =>
    match c with
    | .done own past T k b =>
      let ds := restoreDimensions park own
      if b then .large ds park.i park.j park.q ⟨past,T,k⟩
      else .fallback ds (some ⟨past,T,k⟩) (.start .identity park.i park.j park.q)
    | _ => .span park (SpanMachine.step c)
  | .fallback d s c => .fallback d s (RectangleFallbackMachine.step c)
  | .large d i j q s => .large d i j q s

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

def Within (n : ℕ) (c d : Config) : Prop := ∃ k≤n, run k c=d

theorem join {n k : ℕ} {c d e : Config} (h : Within n c d) (g : Within k d e) :
    Within (n+k) c e := by
  obtain ⟨i,hi,hc⟩ := h
  obtain ⟨j,hj,hd⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [run_add,hc,hd]⟩

theorem one {c d : Config} (e : step c=d) : Within 1 c d := ⟨1,le_rfl,e⟩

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

def frontDone (c : Front) : Prop := ∃ b x y, c.phase=.done b x y

theorem front_lift (rank q : Word) (n : ℕ) (x y : Front)
    (h : RectangleFrontMachine.run n x=y) : Within n (.front rank q x) (.front rank q y) := by
  refine lift (.front rank q) RectangleFrontMachine.run RectangleFrontMachine.step frontDone
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n x y h
  · intro c h
    obtain ⟨b,i,j,e⟩ := h
    simp only [RectangleFrontMachine.step,e,RectangleFrontMachine.active]
  · intro c hc
    rcases c with ⟨p,m,n,x,y,pc,ls,rs⟩
    cases p <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)

def spanDone (c : Span) : Prop := ∃ own past s t b, c=.done own past s t b

theorem span_lift (p : SpanFrame) (n : ℕ) (x y : Span)
    (h : SpanMachine.run n x=y) : Within n (.span p x) (.span p y) := by
  refine lift (.span p) SpanMachine.run SpanMachine.step spanDone
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n x y h
  · intro c h
    obtain ⟨a,b,s,t,r,he⟩ := h
    subst c
    rfl
  · intro c hc
    cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,_,rfl⟩)

theorem fallback_run (d : Dimensions) (s : Option SpanData) (n : ℕ) (c : Fallback) :
    run n (.fallback d s c)=.fallback d s (RectangleFallbackMachine.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

def start (w m n rank q i j : ℕ) : Config :=
  .front (bits w rank) (bits w q) (RectangleFrontMachine.start w m n i j)

def result : Config → Option Word
  | .fallback _ _ c => RectangleFallbackMachine.result c
  | _ => none

def dim (w m n rank : ℕ) : Dimensions := ⟨bits w m,bits w n,bits w rank⟩

def parked (w m n q i j : ℕ) (b : Bool) : SpanFrame :=
  ⟨b,if b then bits w m else bits w n,bits w i,bits w j,bits w q⟩

theorem select_min (w m n : ℕ) (hm : m<2^w) (hn : n<2^w) :
    (if (conditional w m n).1.2 then n else m)=min m n := by
  simp only [conditional_spec hm hn]
  by_cases h : n≤m
  · simp [h]
  · simp [h,min_eq_left (by omega : m≤n)]

theorem select_min_word (w m n : ℕ) (hm : m<2^w) (hn : n<2^w) :
    (if (conditional w m n).1.2 then bits w n else bits w m)=bits w (min m n) := by
  rw [←select_min w m n hm hn]; split <;> rfl

theorem inside_flags (w i N : ℕ) (hi : i<2^w) (hN : N<2^w) :
    (!(conditional w i N).1.2)=decide (i<N) := by
  rw [conditional_spec hi hN]
  by_cases h : i<N
  · have he : ¬ (N ≤ i) := by omega
    simp [h,he]
  · have he : N ≤ i := by omega
    simp [h,he]

theorem raw_front {w m n rank q i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hi : i<2^w) (hj : j<2^w) :
    Within (24*w+12) (start w m n rank q i j)
      (.front (bits w rank) (bits w q)
        (RectangleFrontMachine.frame
          (.done (conditional w m n).1.2 (decide (i<min m n)) (decide (j<min m n)))
          (bits w m) (bits w n) (bits w i) (bits w j))) := by
  obtain ⟨k,hk,e⟩ := RectangleFrontMachine.front_input w m n i j
  change _=RectangleFrontMachine.frame
    (.done (conditional w m n).1.2
      (!(conditional w i (if (conditional w m n).1.2 then n else m)).1.2)
      (!(conditional w j (if (conditional w m n).1.2 then n else m)).1.2)) _ _ _ _ at e
  have hN : min m n<2^w := (min_le_left _ _).trans_lt hm
  rw [select_min w m n hm hn,inside_flags w i _ hi hN,inside_flags w j _ hj hN] at e
  obtain ⟨k',hk',he⟩ := front_lift (bits w rank) (bits w q) k _ _ e
  exact ⟨k',by unfold PreservedCompareMachine.price at hk; omega,he⟩

def spanData (w N rank : ℕ) : SpanData :=
  let L := w+5
  ⟨⟨bits L (if N<rank then N else N-rank),bits L (N-rank),bits L 1⟩,bits L (N-rank+1),bits L 23⟩

theorem parked_dimensions (w m n rank q i j : ℕ) (hm : m<2^w) (hn : n<2^w) :
    restoreDimensions (parked w m n q i j (conditional w m n).1.2)
      ⟨bits w (min m n),bits w rank⟩=dim w m n rank := by
  rw [←select_min w m n hm hn]
  cases (conditional w m n).1.2 <;> rfl

theorem raw_inside_span {w m n rank q i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<min m n) (hj : j<min m n) :
    Within (93*w+353) (start w m n rank q i j)
      (.span (parked w m n q i j (conditional w m n).1.2)
        (.done ⟨bits w (min m n),bits w rank⟩ (spanData w (min m n) rank).past
          (spanData w (min m n) rank).span (spanData w (min m n) rank).cutoff
          (decide (23≤min m n-rank+1)))) := by
  have hN : min m n<2^w := (min_le_left _ _).trans_lt hm
  have he := raw_front (rank := rank) (q := q) hm hn (hi.trans hN) (hj.trans hN)
  simp only [hi,hj,decide_true] at he
  have e : step (.front (bits w rank) (bits w q) (RectangleFrontMachine.frame
      (.done (conditional w m n).1.2 true true) (bits w m) (bits w n) (bits w i) (bits w j)))=
      .span (parked w m n q i j (conditional w m n).1.2) (SpanMachine.start (bits w (min m n)) (bits w rank)) := by
    change Config.span (parked w m n q i j (conditional w m n).1.2)
      (SpanMachine.start (if (conditional w m n).1.2 then bits w n else bits w m) (bits w rank))=_
    rw [select_min_word w m n hm hn]
  obtain ⟨k,hk,hs⟩ := SpanMachine.physical_span hN hk
  obtain ⟨k',hk',ha⟩ := span_lift (parked w m n q i j (conditional w m n).1.2) k _ _ hs
  have c := join (join he (one e)) (show Within (69*w+340) _ _ from ⟨k',hk'.trans hk,ha⟩)
  simpa only [show 24*w+12+1+(69*w+340)=93*w+353 by omega,spanData] using c

theorem raw_large_boundary {w m n rank q i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    Within (93*w+354) (start w m n rank q i j)
      (.large (dim w m n rank) (bits w i) (bits w j) (bits w q) (spanData w (min m n) rank)) := by
  have h := raw_inside_span (q := q) hm hn hk hi hj
  simp only [hL,decide_true] at h
  have e : step (.span (parked w m n q i j (conditional w m n).1.2)
      (.done ⟨bits w (min m n),bits w rank⟩ (spanData w (min m n) rank).past
        (spanData w (min m n) rank).span (spanData w (min m n) rank).cutoff true))=
      .large (dim w m n rank) (bits w i) (bits w j) (bits w q) (spanData w (min m n) rank) := by
    change Config.large (restoreDimensions (parked w m n q i j (conditional w m n).1.2)
      ⟨bits w (min m n),bits w rank⟩) _ _ _ _=_
    rw [parked_dimensions w m n rank q i j hm hn]
    rfl
  simpa only [show 93*w+353+1=93*w+354 by omega] using join h (one e)

theorem raw_simple_outside {w m n rank q i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hi : i<2^w) (hj : j<2^w) (h : ¬ i<min m n ∨ ¬ j<min m n) :
    ∃ mode, mode≠RectangleFallbackMachine.Mode.identity ∧
      RectangleFallbackMachine.branch (decide (i<min m n)) (decide (j<min m n))
        (decide (23≤min m n-rank+1))=some mode ∧
      Within (24*w+13) (start w m n rank q i j)
        (.fallback (dim w m n rank) none (.start mode (bits w i) (bits w j) (bits w q))) := by
  have hf := raw_front (rank := rank) (q := q) hm hn hi hj
  by_cases hl : i<min m n
  · have hr : ¬j<min m n := h.resolve_left (fun ha => ha hl)
    refine ⟨.value,by decide,by simp [RectangleFallbackMachine.branch,hl,hr],?_⟩
    simp only [hl,hr,decide_true,decide_false] at hf
    have he : step (.front (bits w rank) (bits w q) (RectangleFrontMachine.frame
        (.done (conditional w m n).1.2 true false) (bits w m) (bits w n) (bits w i) (bits w j)))=
      .fallback (dim w m n rank) none (.start .value (bits w i) (bits w j) (bits w q)) := rfl
    simpa only [show 24*w+12+1=24*w+13 by omega] using join hf (one he)
  · refine ⟨.zero,by decide,by simp [RectangleFallbackMachine.branch,hl],?_⟩
    simp only [hl,decide_false] at hf
    have he : step (.front (bits w rank) (bits w q) (RectangleFrontMachine.frame
        (.done (conditional w m n).1.2 false (decide (j<min m n))) (bits w m) (bits w n) (bits w i) (bits w j)))=
      .fallback (dim w m n rank) none (.start .zero (bits w i) (bits w j) (bits w q)) := rfl
    simpa only [show 24*w+12+1=24*w+13 by omega] using join hf (one he)

theorem raw_small_boundary {w m n rank q i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<min m n) (hj : j<min m n) (hL : ¬23≤min m n-rank+1) :
    Within (93*w+354) (start w m n rank q i j)
      (.fallback (dim w m n rank) (some (spanData w (min m n) rank))
        (.start .identity (bits w i) (bits w j) (bits w q))) := by
  have h := raw_inside_span (q := q) hm hn hk hi hj
  simp only [hL,decide_false] at h
  have e : step (.span (parked w m n q i j (conditional w m n).1.2)
      (.done ⟨bits w (min m n),bits w rank⟩ (spanData w (min m n) rank).past
        (spanData w (min m n) rank).span (spanData w (min m n) rank).cutoff false))=
      .fallback (dim w m n rank) (some (spanData w (min m n) rank))
        (.start .identity (bits w i) (bits w j) (bits w q)) := by
    change Config.fallback (restoreDimensions (parked w m n q i j (conditional w m n).1.2)
      ⟨bits w (min m n),bits w rank⟩) _ _=_
    rw [parked_dimensions w m n rank q i j hm hn]
    rfl
  simpa only [show 93*w+353+1=93*w+354 by omega] using join h (one e)

theorem raw_simple_payoff {A w m n rank q i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<2^w) (hj : j<2^w)
    (hs : ¬i<min m n ∨ ¬j<min m n ∨ ¬23≤min m n-rank+1) :
    ∃ ticks≤116*w+367,
      result (run ticks (start w m n rank q i j))=some (bits w (rectPayoff A m n rank q i j)) := by
  have proceed (mode : RectangleFallbackMachine.Mode) (s : Option SpanData)
      (h : RectangleFallbackMachine.branch (decide (i<min m n)) (decide (j<min m n))
        (decide (23≤min m n-rank+1))=some mode)
      {N : ℕ} (hN : N≤93*w+354)
      (ha : Within N (start w m n rank q i j) (.fallback (dim w m n rank) s
        (.start mode (bits w i) (bits w j) (bits w q)))) :
      ∃ ticks≤116*w+367,
        result (run ticks (start w m n rank q i j))=some (bits w (rectPayoff A m n rank q i j)) := by
    obtain ⟨n,hn,e⟩ := ha
    obtain ⟨k,hk,g⟩ := RectangleFallbackMachine.selected_fallback (A := A) (q := q) hi hj h
    exact ⟨n+k,by omega,by rw [run_add,e,fallback_run]; exact g⟩
  by_cases hout : ¬i<min m n ∨ ¬j<min m n
  · obtain ⟨m',_,hm',ha⟩ := raw_simple_outside (rank := rank) (q := q) hm hn hi hj hout
    exact proceed m' none hm' (by omega) ha
  · have hl : i<min m n := by omega
    have hr : j<min m n := by omega
    have hL : ¬23≤min m n-rank+1 := by omega
    exact proceed .identity (some (spanData w (min m n) rank))
      (by simp [RectangleFallbackMachine.branch,hl,hr,hL]) le_rfl
      (raw_small_boundary hm hn hk hl hr hL)

end Patience.Orders.Query.RectangleRawSimpleMachine
