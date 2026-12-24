module
public import Patience.OrdersStackFanoutMachine
public import Patience.OrdersTernaryLookupRefinement
public import Patience.OrdersFieldScanCost

/-! # One counted product/equality site on physical ternary stacks

The source site is Gates.prodGate. The two factors are physically copied,
and the index is physically fanned out before adding the two convolution
terminators. The convolution receives the existing physical factor and
count stack banks by alias, and the target uses restoring monic lookup.
This module does not implement the surrounding repeated scan. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.ProductGateMachine

open Patience.Orders

inductive Phase where
  | copyLeft | copyRight | copyIndex | addLeft | addRight
  | convolve | lookup | loadProduct | loadTarget (x : K)
  | emit (b : Bool) | done | mismatch
deriving DecidableEq, Repr

private def phaseCode : Phase → Fin 12 × K × Bool
  | .copyLeft => (0,0,false)
  | .copyRight => (1,0,false)
  | .copyIndex => (2,0,false)
  | .addLeft => (3,0,false)
  | .addRight => (4,0,false)
  | .convolve => (5,0,false)
  | .lookup => (6,0,false)
  | .loadProduct => (7,0,false)
  | .loadTarget x => (8,x,false)
  | .emit b => (9,0,b)
  | .done => (10,0,false)
  | .mismatch => (11,0,false)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

structure Config where
  phase : Phase
  u : StackFanoutMachine.Config K
  v : StackFanoutMachine.Config K
  index : StackFanoutMachine.Config Unit
  conv : TernaryConvolutionInput.Config
  lookup : TernaryLookupMachine.Config
  out : List Bool
deriving DecidableEq, Repr

/-- The scratch banks of conv are local. Its word/count slots are aliases
for the respective copy banks and remain empty in the stored conv state. -/
def convolutionView (c : Config) : TernaryConvolutionInput.Config :=
  { c.conv with
    left := {c.conv.left with word := c.u.copyA, count := c.index.copyA}
    right := {c.conv.right with word := c.v.copyA, count := c.index.copyB} }

def convolutionWrite (c : Config) (s : TernaryConvolutionInput.Config) : Config :=
  { c with
    u := {c.u with copyA := s.left.word}
    v := {c.v with copyA := s.right.word}
    index := {c.index with copyA := s.left.count, copyB := s.right.count}
    conv := {s with
      left := {s.left with word := [], count := []}
      right := {s.right with word := [], count := []}} }

theorem convolution_alias (c : Config) (s : TernaryConvolutionInput.Config) :
    convolutionView (convolutionWrite c s)=s := by
  cases s with
  | mk stage l r acc output => cases l; cases r; rfl

def lookupView (c : Config) : TernaryLookupMachine.Config :=
  {c.lookup with index := c.index.source}

def lookupWrite (c : Config) (s : TernaryLookupMachine.Config) : Config :=
  {c with index := {c.index with source := s.index}, lookup := {s with index := []}}

theorem lookup_alias (c : Config) (s : TernaryLookupMachine.Config) :
    lookupView (lookupWrite c s)=s := by cases s; rfl

def step (c : Config) : Config :=
  match c.phase with
  | .copyLeft =>
    if c.u.pc=.done then {c with phase := .copyRight}
    else {c with u := StackFanoutMachine.step c.u}
  | .copyRight =>
    if c.v.pc=.done then {c with phase := .copyIndex}
    else {c with v := StackFanoutMachine.step c.v}
  | .copyIndex =>
    if c.index.pc=.done then {c with phase := .addLeft}
    else {c with index := StackFanoutMachine.step c.index}
  | .addLeft => {c with phase := .addRight, index := {c.index with copyA := ()::c.index.copyA}}
  | .addRight => {c with phase := .convolve, index := {c.index with copyB := ()::c.index.copyB}}
  | .convolve =>
    if c.conv.stage=.accumulate ∧ c.conv.acc=.done then {c with phase := .lookup}
    else convolutionWrite c (TernaryConvolutionInput.step (convolutionView c))
  | .lookup =>
    if c.lookup.pc=.done then {c with phase := .loadProduct}
    else lookupWrite c (TernaryLookupMachine.step (lookupView c))
  | .loadProduct =>
    match c.conv.output with
    | x::xs => {c with phase := .loadTarget x, conv := {c.conv with output := xs}}
    | [] => {c with phase := .mismatch}
  | .loadTarget x =>
    match c.lookup.output with
    | y::ys => {c with
        phase := .emit (Gates.eval (Gates.wire y x) Gates.eq)
        lookup := {c.lookup with output := ys}}
    | [] => {c with phase := .mismatch}
  | .emit b => {c with phase := .done, out := b::c.out}
  | .done | .mismatch => c

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

def start (w u v : List K) (i : List Unit) : Config :=
  ⟨.copyLeft,StackFanoutMachine.start false u,StackFanoutMachine.start false v,
    StackFanoutMachine.start true i,TernaryConvolutionInput.start true true [] [] [] [],
    TernaryLookupMachine.start true w [],[]⟩


private theorem fan_stutter {A : Type} (c : StackFanoutMachine.Config A) (h : c.pc=.done)
    (n : ℕ) : StackFanoutMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [StackFanoutMachine.run,StackFanoutMachine.step,h,ih]

theorem prepare_left (n : ℕ) (c : Config) (z : StackFanoutMachine.Config K)
    (hp : c.phase=.copyLeft) (h : StackFanoutMachine.run n c.u=z) (hd : z.pc=.done) :
    ∃ k≤n+1, run k c={c with phase := .copyRight, u := z} := by
  induction n generalizing c with
  | zero =>
    change c.u=z at h
    have q : c.u.pc=.done := by rw [h]; exact hd
    refine ⟨1,by omega,?_⟩
    simp [run,step,hp,q,←h]
  | succ n ih =>
    by_cases q : c.u.pc=.done
    · rw [fan_stutter _ q] at h
      refine ⟨1,by omega,?_⟩
      simp [run,step,hp,q,←h]
    · obtain ⟨j,hj,hj'⟩ := ih {c with u := StackFanoutMachine.step c.u} hp h
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [show step c={c with u := StackFanoutMachine.step c.u} by simp [step,hp,q]]
      exact hj'

theorem prepare_right (n : ℕ) (c : Config) (z : StackFanoutMachine.Config K)
    (hp : c.phase=.copyRight) (h : StackFanoutMachine.run n c.v=z) (hd : z.pc=.done) :
    ∃ k≤n+1, run k c={c with phase := .copyIndex, v := z} := by
  induction n generalizing c with
  | zero =>
    change c.v=z at h
    have q : c.v.pc=.done := by rw [h]; exact hd
    refine ⟨1,by omega,?_⟩
    simp [run,step,hp,q,←h]
  | succ n ih =>
    by_cases q : c.v.pc=.done
    · rw [fan_stutter _ q] at h
      refine ⟨1,by omega,?_⟩
      simp [run,step,hp,q,←h]
    · obtain ⟨j,hj,hj'⟩ := ih {c with v := StackFanoutMachine.step c.v} hp h
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [show step c={c with v := StackFanoutMachine.step c.v} by simp [step,hp,q]]
      exact hj'

theorem prepare_index (n : ℕ) (c : Config) (z : StackFanoutMachine.Config Unit)
    (hp : c.phase=.copyIndex) (h : StackFanoutMachine.run n c.index=z) (hd : z.pc=.done) :
    ∃ k≤n+1, run k c={c with phase := .addLeft, index := z} := by
  induction n generalizing c with
  | zero =>
    change c.index=z at h
    have q : c.index.pc=.done := by rw [h]; exact hd
    refine ⟨1,by omega,?_⟩
    simp [run,step,hp,q,←h]
  | succ n ih =>
    by_cases q : c.index.pc=.done
    · rw [fan_stutter _ q] at h
      refine ⟨1,by omega,?_⟩
      simp [run,step,hp,q,←h]
    · obtain ⟨j,hj,hj'⟩ := ih {c with index := StackFanoutMachine.step c.index} hp h
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [show step c={c with index := StackFanoutMachine.step c.index} by simp [step,hp,q]]
      exact hj'


private theorem conv_stutter (c : TernaryConvolutionInput.Config)
    (hp : c.stage=.accumulate) (h : c.acc=.done) (n : ℕ) :
    TernaryConvolutionInput.run n c=c := by
  have hs : TernaryConvolutionInput.step c=c := by
    cases c with
    | mk s l r p out =>
      cases l
      cases r
      simp_all [TernaryConvolutionInput.step,TernaryConvolutionInput.accView,TernaryConvolutionMachine.step]
  induction n with
  | zero => rfl
  | succ n ih => simp [TernaryConvolutionInput.run,hs,ih]

theorem convolution_write_write (c : Config) (x y : TernaryConvolutionInput.Config) :
    convolutionWrite (convolutionWrite c x) y=convolutionWrite c y := by
  cases c with
  | mk p u v i conv l out => cases u; cases v; cases i; rfl

theorem lookup_write_write (c : Config) (x y : TernaryLookupMachine.Config) :
    lookupWrite (lookupWrite c x) y=lookupWrite c y := by
  cases c with
  | mk p u v i conv l out => cases i; rfl

/-- Active convolution components have empty placeholder slots for the
four physical banks named in convolutionView. -/
def bankOK (c : Config) : Prop :=
  c.conv.left.word=[] ∧ c.conv.left.count=[] ∧ c.conv.right.word=[] ∧ c.conv.right.count=[]

theorem convolution_self (c : Config) (h : bankOK c) :
    convolutionWrite c (convolutionView c)=c := by
  cases c with
  | mk p u v i conv look out =>
    cases u
    cases v
    cases i
    cases conv with
    | mk s l r a o =>
      cases l
      cases r
      simp_all [bankOK,convolutionView,convolutionWrite]

theorem prepare_convolution (n : ℕ) (c : Config) (z : TernaryConvolutionInput.Config)
    (hp : c.phase=.convolve) (hb : bankOK c)
    (h : TernaryConvolutionInput.run n (convolutionView c)=z)
    (hs : z.stage=.accumulate) (ha : z.acc=.done) :
    ∃ k≤n+1, run k c={convolutionWrite c z with phase := .lookup} := by
  induction n generalizing c with
  | zero =>
    change convolutionView c=z at h
    have q : c.conv.stage=.accumulate ∧ c.conv.acc=.done := by
      change (convolutionView c).stage=.accumulate ∧ (convolutionView c).acc=.done
      rw [h]; exact ⟨hs,ha⟩
    refine ⟨1,by omega,?_⟩
    simp [run,step,hp,q,←h,convolution_self c hb]
  | succ n ih =>
    by_cases q : c.conv.stage=.accumulate ∧ c.conv.acc=.done
    · have e := conv_stutter (convolutionView c) q.1 q.2 (n+1)
      rw [e] at h
      refine ⟨1,by omega,?_⟩
      simp [run,step,hp,q,←h,convolution_self c hb]
    · let next := convolutionWrite c (TernaryConvolutionInput.step (convolutionView c))
      have he : step c=next := by simp [step,hp,q,next]
      have hw : bankOK next := by simp [next,bankOK,convolutionWrite]
      have hh : TernaryConvolutionInput.run n (convolutionView next)=z := by
        rw [show convolutionView next=TernaryConvolutionInput.step (convolutionView c)
          from convolution_alias _ _]
        exact h
      obtain ⟨j,hj,hj'⟩ := ih next hp hw hh
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [he,hj']
      simp [next,convolution_write_write]

private theorem lookup_stutter (c : TernaryLookupMachine.Config) (h : c.pc=.done)
    (n : ℕ) : TernaryLookupMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [TernaryLookupMachine.run,TernaryLookupMachine.step,h,ih]

theorem lookup_self (c : Config) (h : c.lookup.index=[]) : lookupWrite c (lookupView c)=c := by
  cases c with
  | mk p u v i conv l out => cases i; cases l; simp_all [lookupWrite,lookupView]

theorem prepare_lookup (n : ℕ) (c : Config) (z : TernaryLookupMachine.Config)
    (hp : c.phase=.lookup) (hb : c.lookup.index=[])
    (h : TernaryLookupMachine.run n (lookupView c)=z) (hd : z.pc=.done) :
    ∃ k≤n+1, run k c={lookupWrite c z with phase := .loadProduct} := by
  induction n generalizing c with
  | zero =>
    change lookupView c=z at h
    have q : c.lookup.pc=.done := by change (lookupView c).pc=.done; rw [h]; exact hd
    refine ⟨1,by omega,?_⟩
    simp [run,step,hp,q,←h,lookup_self c hb]
  | succ n ih =>
    by_cases q : c.lookup.pc=.done
    · have e := lookup_stutter (lookupView c) q (n+1)
      rw [e] at h
      refine ⟨1,by omega,?_⟩
      simp [run,step,hp,q,←h,lookup_self c hb]
    · let next := lookupWrite c (TernaryLookupMachine.step (lookupView c))
      have he : step c=next := by simp [step,hp,q,next]
      have hh : TernaryLookupMachine.run n (lookupView next)=z := by
        rw [show lookupView next=TernaryLookupMachine.step (lookupView c) from lookup_alias _ _]
        exact h
      obtain ⟨j,hj,hj'⟩ := ih next hp rfl hh
      refine ⟨j+1,by omega,?_⟩
      change run j (step c)=_
      rw [he,hj']
      simp [next,lookup_write_write]

private theorem stage_or_initial (n : ℕ) (c : TernaryConvolutionInput.Config)
    (h : c.stage=.accumulate ∨ c.acc=.left 0) :
    let d := TernaryConvolutionInput.run n c
    d.stage=.accumulate ∨ d.acc=.left 0 := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih =>
    apply ih
    cases hs : c.stage with
    | accumulate => exact Or.inl (by simp [TernaryConvolutionInput.step,hs])
    | buildLeft =>
      have h' : c.acc=.left 0 := h.resolve_left (by rw [hs]; decide)
      right
      simp [TernaryConvolutionInput.step,hs]; split <;> exact h'
    | buildRight =>
      have h' : c.acc=.left 0 := h.resolve_left (by rw [hs]; decide)
      right
      simp [TernaryConvolutionInput.step,hs]; split <;> exact h'


abbrev Control :=
  Phase × (StackFanoutMachine.PC K × Bool) × (StackFanoutMachine.PC K × Bool) ×
    (StackFanoutMachine.PC Unit × Bool) × TernaryConvolutionInput.Control × TernaryLookupMachine.Control

def control (c : Config) : Control :=
  ⟨c.phase,(c.u.pc,c.u.twice),(c.v.pc,c.v.twice),(c.index.pc,c.index.twice),
    TernaryConvolutionInput.control c.conv,c.lookup.pc⟩

/-- One actual prodGate result. The three original coefficient words are
retained, while this call consumes the supplied unary index. The bound
includes both factor copies, both derived counts, and every local step
of convolution, lookup and equality. -/
theorem prodGate_input {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d)
    (v : Word (a-d)) (t : Fin (a+1)) :
    ∃ k≤9*a+17*t.val+37,
      let z := run k (start (TernaryIterator.encode w) (TernaryIterator.encode u)
        (TernaryIterator.encode v) (List.replicate t.val ()))
      z.phase=.done ∧ z.out=[(Gates.prodGate w u v t).1] ∧
        z.u.source=TernaryIterator.encode u ∧ z.v.source=TernaryIterator.encode v ∧
        z.lookup.word=TernaryIterator.encode w ∧ z.index.source=[] := by
  let xs := TernaryIterator.encode u
  let ys := TernaryIterator.encode v
  let ws := TernaryIterator.encode w
  let I := List.replicate t.val ()
  let c := start ws xs ys I
  let lx : StackFanoutMachine.Config K := ⟨.done,false,xs,[],xs,[]⟩
  let ry : StackFanoutMachine.Config K := ⟨.done,false,ys,[],ys,[]⟩
  let ci : StackFanoutMachine.Config Unit := ⟨.done,true,I,[],I,I⟩
  let c1 := {c with phase := .copyRight, u := lx}
  let c2 := {c1 with phase := .copyIndex, v := ry}
  let c3 := {c2 with phase := .addLeft, index := ci}
  let c4 := {c3 with phase := .convolve, index := {ci with copyA := ()::I, copyB := ()::I}}
  obtain ⟨j,hj,ej⟩ := prepare_left (5*xs.length+2) c lx rfl (StackFanoutMachine.fanout_single xs) rfl
  obtain ⟨k,hk,ek⟩ := prepare_right (5*ys.length+2) c1 ry rfl (StackFanoutMachine.fanout_single ys) rfl
  obtain ⟨l,hl,el⟩ := prepare_index (6*I.length+2) c2 ci rfl (StackFanoutMachine.fanout_double I) rfl
  have e4 : run 2 c3=c4 := rfl
  let x := (Gates.coeffRun (monicCoeff u) (monicCoeff v) t (t+1)).1
  obtain ⟨r,hr,er⟩ := TernaryConvolutionInput.coefficient_input u v true true t
  let dst := TernaryConvolutionInput.run r (convolutionView c4)
  have ed : TernaryConvolutionInput.accView dst=⟨.done,[],[],[x]⟩ := by
    change TernaryConvolutionInput.accView
      (TernaryConvolutionInput.run r (TernaryConvolutionInput.start true true xs ys (()::I) (()::I)))=_
    exact er
  have ha : dst.acc=.done := congrArg TernaryConvolutionMachine.Config.pc ed
  have ho : dst.output=[x] := congrArg TernaryConvolutionMachine.Config.output ed
  have hs : dst.stage=.accumulate := by
    have H := stage_or_initial r (convolutionView c4) (Or.inr rfl)
    change dst.stage=.accumulate ∨ dst.acc=.left 0 at H
    exact H.resolve_right (by rw [ha]; decide)
  obtain ⟨p,hp,ep⟩ := prepare_convolution r c4 dst rfl (by exact ⟨rfl,rfl,rfl,rfl⟩) rfl hs ha
  let c5 := {convolutionWrite c4 dst with phase := .lookup}
  let yc : TernaryLookupMachine.Config := ⟨.done,ws,[],[],[monicCoeff w t]⟩
  have ey : TernaryLookupMachine.run (TernaryLookupMachine.lookupPrice a t) (lookupView c5)=yc :=
    TernaryLookupMachine.monic_lookup w t
  obtain ⟨q,hq,eq⟩ := prepare_lookup (TernaryLookupMachine.lookupPrice a t) c5 yc rfl rfl ey rfl
  let c6 := {lookupWrite c5 yc with phase := .loadProduct}
  have emit : let z := run 3 c6
      z.phase=.done ∧ z.out=[(Gates.prodGate w u v t).1] ∧
        z.u.source=xs ∧ z.v.source=ys ∧ z.lookup.word=ws ∧ z.index.source=[] := by
    have e : c6.conv.output=[x] := ho
    have e' : c6.lookup.output=[monicCoeff w t] := rfl
    simp only [run,step,show c6.phase=.loadProduct from rfl,e,e']
    repeat' (first | rfl | constructor)
  refine ⟨j+k+l+2+p+q+3,?_ ,?_⟩
  · have hxs : xs.length=d := TernaryIterator.encode_length u
    have hys : ys.length=a-d := TernaryIterator.encode_length v
    have hI : I.length=t.val := List.length_replicate
    have hlook := TernaryLookupMachine.lookupPrice_le a t.val
    omega
  · change let z := run (j+k+l+2+p+q+3) c
      z.phase=.done ∧ z.out=[(Gates.prodGate w u v t).1] ∧
        z.u.source=xs ∧ z.v.source=ys ∧ z.lookup.word=ws ∧ z.index.source=[]
    rw [run_add (j+k+l+2+p+q) 3,run_add (j+k+l+2+p) q,run_add (j+k+l+2) p,
      run_add (j+k+l) 2,run_add (j+k) l,run_add j k,ej]
    change let z := run 3 (run q (run p (run 2 (run l (run k c1)))))
      z.phase=.done ∧ z.out=[(Gates.prodGate w u v t).1] ∧
        z.u.source=xs ∧ z.v.source=ys ∧ z.lookup.word=ws ∧ z.index.source=[]
    rw [ek]
    change let z := run 3 (run q (run p (run 2 (run l c2))))
      z.phase=.done ∧ z.out=[(Gates.prodGate w u v t).1] ∧
        z.u.source=xs ∧ z.v.source=ys ∧ z.lookup.word=ws ∧ z.index.source=[]
    rw [el]
    change let z := run 3 (run q (run p (run 2 c3)))
      z.phase=.done ∧ z.out=[(Gates.prodGate w u v t).1] ∧
        z.u.source=xs ∧ z.v.source=ys ∧ z.lookup.word=ws ∧ z.index.source=[]
    rw [e4,ep]
    change let z := run 3 (run q c5)
      z.phase=.done ∧ z.out=[(Gates.prodGate w u v t).1] ∧
        z.u.source=xs ∧ z.v.source=ys ∧ z.lookup.word=ws ∧ z.index.source=[]
    rw [eq]
    exact emit

end Patience.Orders.FieldSearch.ProductGateMachine
