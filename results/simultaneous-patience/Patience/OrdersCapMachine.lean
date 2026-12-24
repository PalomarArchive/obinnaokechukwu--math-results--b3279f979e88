module
public import Patience.OrdersCapArithmeticMachine

/-! # The full physical capRun on the retained raw span
The original scale/translate, entire raw square root, narrowing and
post-root quotient are connected by actual finite mode-switch steps.
All leftover live banks are retained, never discarded by a reset; the
actual unary width tape produced at widening is consumed by narrowing.
-/
@[expose] public section
namespace Patience.Orders.Query.CapMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Op := CapArithmeticMachine.Config
abbrev Width := CapWidthMachine.Config
abbrev Sqrt := RawSqrtMachine.Config
abbrev Narrow := CapNarrowMachine.Config

structure Kept where
  source : Word
  literal : Word
  extra : Word
  count : List Unit
deriving DecidableEq, Repr

def keep (r : CapArithmeticMachine.Result) : Kept := ⟨r.source,r.literal,r.extra,r.count⟩

structure BeforeSqrt where
  minus3 : Kept
  scale4 : Kept
  add1 : Kept
deriving DecidableEq, Repr

structure AfterSqrt where
  before : BeforeSqrt
  arg : Word
  hot : Word
deriving DecidableEq, Repr

inductive Stage
  | sub3 (w : List Unit)
  | scale (w : List Unit) (sub : Kept)
  | add1 (w : List Unit) (sub scale : Kept)
  | sub1 (p : AfterSqrt)
  | half (p : AfterSqrt) (sub : Kept)
deriving DecidableEq, Repr

def stageTag : Stage → Fin 5
  | .sub3 _ => 0
  | .scale _ _ => 1
  | .add1 _ _ _ => 2
  | .sub1 _ => 3
  | .half _ _ => 4

inductive Config
  | width (c : Width)
  | arith (s : Stage) (c : Op)
  | sqrt (count : List Unit) (p : BeforeSqrt) (c : Sqrt)
  | narrow (p : AfterSqrt) (c : Narrow)
  | done (p : AfterSqrt) (sub : Kept) (c : CapArithmeticMachine.Result)
deriving DecidableEq, Repr

abbrev Control := (CapWidthMachine.Phase × Fin 4) ⊕
  ((Fin 5 × CapArithmeticMachine.Control) ⊕ (RawSqrtMachine.Control ⊕ (CapNarrowMachine.Phase ⊕ Unit)))

def control : Config → Control
  | .width c => .inl (c.pc,c.bump)
  | .arith s c => .inr (.inl (stageTag s,CapArithmeticMachine.control c))
  | .sqrt _ _ c => .inr (.inr (.inl (RawSqrtMachine.control c)))
  | .narrow _ c => .inr (.inr (.inr (.inl c.pc)))
  | .done _ _ _ => .inr (.inr (.inr (.inr ())))

def step : Config → Config
  | .width c =>
    match c with
    | ⟨.done,_,[],[],xs,w⟩ => .arith (.sub3 w) (CapArithmeticMachine.start .minus3 xs)
    | _ => .width (CapWidthMachine.step c)
  | .arith s c =>
    match c with
    | .done r =>
      match s with
      | .sub3 w => .arith (.scale w (keep r)) (CapArithmeticMachine.start .scale4 r.out)
      | .scale w sub => .arith (.add1 w sub (keep r)) (CapArithmeticMachine.start .add1 r.out)
      | .add1 w sub scaled => .sqrt w ⟨sub,scaled,keep r⟩ (.init (SqrtInitMachine.start r.out))
      | .sub1 p => .arith (.half p (keep r)) (CapArithmeticMachine.start .half2 r.out)
      | .half p sub => .done p sub r
    | _ => .arith s (CapArithmeticMachine.step c)
  | .sqrt count p c =>
    match c with
    | .loop (.done arg root hot) => .narrow ⟨p,arg,hot⟩ (CapNarrowMachine.start count root)
    | _ => .sqrt count p (RawSqrtMachine.step c)
  | .narrow p c =>
    match c with
    | ⟨.done,[],[],[],root⟩ => .arith (.sub1 p) (CapArithmeticMachine.start .minus1 root)
    | _ => .narrow p (CapNarrowMachine.step c)
  | .done p s r => .done p s r

def start (xs : Word) : Config := .width (CapWidthMachine.start 3 xs)

def result : Config → Option Word
  | .done _ _ c => some c.out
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

theorem width_lift (n : ℕ) (q z : Width) (h : CapWidthMachine.run n q=z) :
    Within n (.width q) (.width z) := by
  refine lift .width CapWidthMachine.run CapWidthMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [CapWidthMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,k,x,y,z,w⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

def arithDone (c : Op) : Prop := ∃ r, c=.done r

theorem arith_lift (s : Stage) (n : ℕ) (q z : Op)
    (h : CapArithmeticMachine.run n q=z) : Within n (.arith s q) (.arith s z) := by
  refine lift (.arith s) CapArithmeticMachine.run CapArithmeticMachine.step arithDone
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    obtain ⟨r,hr⟩ := h
    subst c
    rfl
  · intro c hc
    cases c <;> first | rfl | exact False.elim (hc ⟨_,rfl⟩)

theorem arith_bounded (s : Stage) (n : ℕ) (q z : Op)
    (h : CapArithmeticMachine.Within n q z) : Within n (.arith s q) (.arith s z) := by
  obtain ⟨k,hk,hr⟩ := h
  obtain ⟨i,hi,e⟩ := arith_lift s k q z hr
  exact ⟨i,hi.trans hk,e⟩

def sqrtDone (c : Sqrt) : Prop := ∃ a r h, c=.loop (.done a r h)

theorem sqrt_lift (ts : List Unit) (p : BeforeSqrt) (n : ℕ) (q z : Sqrt)
    (h : RawSqrtMachine.run n q=z) : Within n (.sqrt ts p q) (.sqrt ts p z) := by
  refine lift (.sqrt ts p) RawSqrtMachine.run RawSqrtMachine.step sqrtDone
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    obtain ⟨a,r,hot,e⟩ := h
    subst c
    rfl
  · intro c hc
    cases c with
    | init _ => rfl
    | loop q => cases q <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)

theorem sqrt_bounded (ts : List Unit) (p : BeforeSqrt) (n : ℕ) (q z : Sqrt)
    (h : RawSqrtMachine.Within n q z) : Within n (.sqrt ts p q) (.sqrt ts p z) := by
  obtain ⟨k,hk,hr⟩ := h
  obtain ⟨i,hi,e⟩ := sqrt_lift ts p k q z hr
  exact ⟨i,hi.trans hk,e⟩

theorem narrow_lift (p : AfterSqrt) (n : ℕ) (q z : Narrow)
    (h : CapNarrowMachine.run n q=z) : Within n (.narrow p q) (.narrow p z) := by
  refine lift (.narrow p) CapNarrowMachine.run CapNarrowMachine.step (fun c => c.pc=.done)
    (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ n q z h
  · intro c h
    simp only [CapNarrowMachine.step,h]
  · intro c hc
    rcases c with ⟨pc,u,x,s,z⟩
    cases pc <;> first | rfl | exact False.elim (hc rfl)

def price (ell : ℕ) :=
  let w := ell+3
  5*ell+42*w^2+190*w+103+RawSqrtMachine.price w

set_option maxHeartbeats 1200000 in
theorem exact_cap {ell T : ℕ} (ht : T<2^ell) :
    ∃ k≤price ell, ∃ p s r, run k (start (bits ell T))=.done p s r ∧
      r.out=bits (ell+3) (Query.cap T) := by
  let w := ell+3
  let d := T-3
  let z := 4*d
  let a := z+1
  let rt := a.sqrt
  let v := rt-1
  let width := List.replicate w ()
  have hw : 2^w=2^ell*8 := by unfold w; rw [pow_add]; rfl
  have hpos : 0<2^ell := by positivity
  have hT : T<2^w := by omega
  have hd : d<2^w := by change T-3<2^w; omega
  have ha : a<2^w := by change 4*(T-3)+1<2^w; omega
  have hz : z<2^w := by change 4*(T-3)<2^w; change 4*(T-3)+1<2^w at ha; omega
  have hr : rt<2^w := (Nat.sqrt_le_self a).trans_lt ha
  have hv : v<2^w := by change rt-1<2^w; omega
  have h0 := width_lift _ _ _ (CapWidthMachine.widens 3 ht)
  have e0 : step (.width ⟨.done,3,[],[],bits w T,width⟩)=
    .arith (.sub3 width) (CapArithmeticMachine.start .minus3 (bits w T)) := rfl
  let p0 : CapArithmeticMachine.Result :=
    ⟨bits w T,bits w 3,bits w (if T<3 then T else d),[],bits w d⟩
  have h1 := arith_bounded (.sub3 width)
    _ _ _ (CapArithmeticMachine.physical_minus true hT (show 3<2^w by omega))
  have e1 : step (.arith (.sub3 width) (.done p0))=
      .arith (.scale width (keep p0)) (CapArithmeticMachine.start .scale4 (bits w d)) := rfl
  let p1 : CapArithmeticMachine.Result := ⟨bits w d,bits w 4,[],[],bits w z⟩
  have h2 := arith_bounded (.scale width (keep p0))
    _ _ _ (CapArithmeticMachine.physical_scale4 (show 4<2^w by omega) hd hz)
  have e2 : step (.arith (.scale width (keep p0)) (.done p1))=
      .arith (.add1 width (keep p0) (keep p1)) (CapArithmeticMachine.start .add1 (bits w z)) := rfl
  let p2 : CapArithmeticMachine.Result := ⟨bits w z,bits w 1,[],[],bits w a⟩
  let pre : BeforeSqrt := ⟨keep p0,keep p1,keep p2⟩
  have h3 := arith_bounded (.add1 width (keep p0) (keep p1)) _ _ _ (CapArithmeticMachine.physical_add1 ha)
  have e3 : step (.arith (.add1 width (keep p0) (keep p1)) (.done p2))=
    .sqrt width pre (.init (SqrtInitMachine.start (bits w a))) := rfl
  have h4 := sqrt_bounded width pre _ _ _ (RawSqrtMachine.exact_integer_sqrt ha)
  let post : AfterSqrt := ⟨pre,bits (sqrtWidth w) a,bits (sqrtWidth w) 0⟩
  have e4 : step (.sqrt width pre
      (.loop (.done (bits (sqrtWidth w) a) (bits (sqrtWidth w) rt) (bits (sqrtWidth w) 0))))=
      .narrow post (CapNarrowMachine.start width (bits (sqrtWidth w) rt)) := rfl
  have h5 := narrow_lift post _ _ _ (CapNarrowMachine.narrows hr)
  have e5 : step (.narrow post ⟨.done,[],[],[],bits w rt⟩)=
      .arith (.sub1 post) (CapArithmeticMachine.start .minus1 (bits w rt)) := rfl
  let p3 : CapArithmeticMachine.Result :=
    ⟨bits w rt,bits w 1,bits w (if rt<1 then rt else v),[],bits w v⟩
  have h6 := arith_bounded (.sub1 post)
    _ _ _ (CapArithmeticMachine.physical_minus false hr (show 1<2^w by omega))
  have e6 : step (.arith (.sub1 post) (.done p3))=
      .arith (.half post (keep p3)) (CapArithmeticMachine.start .half2 (bits w v)) := rfl
  let p4 : CapArithmeticMachine.Result :=
    ⟨bits w v,bits (w+1) 2,bits (w+1) (v%2),List.replicate (w+1) (),bits w (v/2)⟩
  have h7 := arith_bounded (.half post (keep p3)) _ _ _
    (CapArithmeticMachine.physical_half (show 2<2^w by omega) hv)
  have e7 : step (.arith (.half post (keep p3)) (.done p4))=.done post (keep p3) p4 := rfl
  have hp := join (join (join (join (join h0 (one e0)) h1) (one e1)) h2) (one e2)
  have hq := join (join (join (join (join (join hp h3) (one e3)) h4) (one e4)) h5) (one e5)
  have hf := join (join (join (join hq h6) (one e6)) h7) (one e7)
  obtain ⟨k,hk,he⟩ := hf
  refine ⟨k,?_,post,keep p3,p4,he,rfl⟩
  simp only [CapWidthMachine.price,show (3 : Fin 4).val=3 from rfl] at hk
  change k≤5*ell+42*w^2+190*w+103+RawSqrtMachine.price w
  change k≤5*ell+2*3+3+1+(35*w+18)+1+(20*w^2+29*w+11)+1+(26*w+13)+1+
     RawSqrtMachine.price w+1+(6*w+4)+1+(35*w+18)+1+(22*w^2+59*w+22)+1 at hk
  omega

theorem physical_capRun {ell T : ℕ} (ht : T<2^ell) :
    ∃ k≤price ell,
      result (run k (start (bits ell T)))=some (bits (ell+3) (capRun ell T).1) := by
  obtain ⟨k,hk,p,s,r,he,hout⟩ := exact_cap ht
  rw [capRun_spec ht]
  exact ⟨k,hk,by rw [he]; exact congrArg some hout⟩

end Patience.Orders.Query.CapMachine
