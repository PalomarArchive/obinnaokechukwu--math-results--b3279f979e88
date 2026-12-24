module
public import Patience.OrdersRectangleGreedyTraceMachine
public import Patience.OrdersRecipeRecordStreamMachine

/-! # Raw large rectangle through full physical prepared tensor stream
The actual raw numeric recipe generates every actual source record,
then that same physical record tape enters TensorStreamGenerator. Its
width accumulator is initialized by a paid literal scan, not supplied.
No prepared factor list, width tape or factor record arrives from
outside this pipeline. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePreparedTensorMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Tape := List Unit
abbrev Src := List TensorStreamGenerator.Symbol
abbrev Payload := List TensorStreamMachine.Symbol
abbrev Raw := RectangleGreedyTraceMachine.Config

structure Parked where
  raw : RectangleGreedyTraceMachine.Parked
  finalDepth : Tape
  cap : Word
  order : Word

structure Saved where
  p : Parked
  finalLevel : Tape
  template : Word
  width : Tape

def moved (p : RectangleGreedyTraceMachine.Parked) : RectangleGreedyTraceMachine.Parked :=
  {p with init := {p.init with count := []}}

inductive Config
  | raw (c : Raw)
  | emit (p : Parked) (c : RecipeRecordStreamMachine.Config)
  | literal (p : Parked) (j w : Tape) (q : Src) (c : SpanWordTransformMachine.Config)
  | prepare (p : Saved) (c : TensorStreamGenerator.Config)

abbrev Control := RectangleGreedyTraceMachine.Control ⊕ (RecipeRecordStreamMachine.Control ⊕
  (SpanWordTransformMachine.Phase ⊕ TensorStreamGenerator.Control))

def control : Config → Control
  | .raw c => .inl (RectangleGreedyTraceMachine.control c)
  | .emit _ c => .inr (.inl (RecipeRecordStreamMachine.control c))
  | .literal _ _ _ _ c => .inr (.inr (.inl c.pc))
  | .prepare _ c => .inr (.inr (.inr (TensorStreamGenerator.control c)))

def step : Config → Config
  | .raw (.trace p (.done f d)) =>
    .emit ⟨moved p,f.level,f.cap,f.product⟩ (RecipeRecordStreamMachine.start p.init.count d f.template)
  | .raw c => .raw (RectangleGreedyTraceMachine.step c)
  | .emit p (.suffix w (.done j t q)) =>
    .literal p j w q (SpanWordTransformMachine.start (.literal 1) t)
  | .emit p c => .emit p (RecipeRecordStreamMachine.step c)
  | .literal p j w q ⟨.done,t,[],[],x⟩ =>
    .prepare ⟨p,j,t,w⟩ (TensorStreamGenerator.state q x [])
  | .literal p j w q c => .literal p j w q (SpanWordTransformMachine.step c)
  | .prepare p c => .prepare p (TensorStreamGenerator.step c)

def start (exp : Tape) (w m n rank q i j : ℕ) : Config :=
  .raw (RectangleGreedyTraceMachine.start exp w m n rank q i j)

def result : Config → Option Payload
  | .prepare _ c => if c.phase=.done then some c.out else none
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

theorem raw_lift (k : ℕ) (q z : Raw) (h : RectangleGreedyTraceMachine.run k q=z) :
    Within k (.raw q) (.raw z) := by
  let stop : Raw → Prop := fun c => ∃ p f d, c=.trace p (.done f d)
  refine lift Config.raw RectangleGreedyTraceMachine.run RectangleGreedyTraceMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k q z h
  · rintro c ⟨p,f,d,rfl⟩
    rfl
  · intro c hc
    cases c with
    | raw _ => rfl
    | trace p c => cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,rfl⟩)

theorem emit_lift (p : Parked) (k : ℕ) (q z : RecipeRecordStreamMachine.Config)
    (h : RecipeRecordStreamMachine.Within k q z) : Within k (.emit p q) (.emit p z) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨l,hl,eq⟩ := lift (.emit p) RecipeRecordStreamMachine.run RecipeRecordStreamMachine.step
    (fun c => ∃ j w t q, c=.suffix w (.done j t q)) (fun _ => rfl) (fun _ _ => rfl)
    (by rintro c ⟨j,w,t,q,rfl⟩; rfl)
    (by
      intro c hc
      cases c with
      | suffix w c => cases c <;> first | rfl | exact False.elim (hc ⟨_,_,_,_,rfl⟩)
      | _ => rfl) i q z he
  exact ⟨l,hl.trans hi,eq⟩

theorem literal_lift (p : Parked) (j w : Tape) (q : Src) (k : ℕ)
    (a z : SpanWordTransformMachine.Config) (h : SpanWordTransformMachine.run k a=z) :
    Within k (.literal p j w q a) (.literal p j w q z) := by
  let stop : SpanWordTransformMachine.Config → Prop := fun c => ∃ t a, c=⟨.done,t,[],[],a⟩
  refine lift (.literal p j w q) SpanWordTransformMachine.run SpanWordTransformMachine.step
    stop (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ k a z h
  · rintro c ⟨t,a,rfl⟩
    rfl
  · intro c hc
    rcases c with ⟨pc,t,tmp,rev,a⟩
    cases pc <;> try rfl
    cases tmp <;> cases rev <;> first | rfl | exact False.elim (hc ⟨_,_,rfl⟩)

theorem prepare_run (p : Saved) (k : ℕ) (c : TensorStreamGenerator.Config) :
    run k (.prepare p c)=.prepare p (TensorStreamGenerator.run k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih _

abbrev Digits := List (Fin 13)
def sourceDigits (A R : ℕ) : Digits :=
  let n := depth A R
  (RecipeGreedyTraceMachine.trace R n 0 (2^(Nat.log 2 (R/stock n)))).reverse


def emitPrice (A R : ℕ) :=
  let W := W (lastLevel A R+1) R
  RecipeRecordStreamMachine.price W (Nat.log 2 (R/stock (depth A R))) (sourceDigits A R)+1+
    SpanWordTransformMachine.price (W+1)+1+TensorStreamGenerator.prefixCharge W (recipe A R)+1

def price (A w R : ℕ) := RectangleGreedyTraceMachine.price A w R+1+emitPrice A R

theorem trace_length (R j n c : ℕ) : (RecipeGreedyTraceMachine.trace R n j c).length=n := by
  induction n generalizing j c with
  | zero => rfl
  | succ n ih => simp only [RecipeGreedyTraceMachine.trace,List.length_cons,ih]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem physical_prepare_recipe (A R : ℕ) (hR : 0<R) (p : Parked) :
    let W := W (lastLevel A R+1) R
    let e := Nat.log 2 (R/stock (depth A R))
    Within (emitPrice A R) (.emit p (RecipeRecordStreamMachine.start (List.replicate e ()) (sourceDigits A R)
      (List.replicate W false)))
      (.prepare ⟨p,List.replicate (depth A R) (),List.replicate (W+1) false,List.replicate (W+1) ()⟩
        ⟨.done,[],⟨.done,[],[],bits (W+1) (width (recipe A R)),[],[],MultiplicationMachine.cleanInner⟩,
         TensorStreamMachine.prepared W (recipe A R)⟩) := by
  let L := lastLevel A R+1
  let W := Binary.W L R
  let d := depth A R
  let e := Nat.log 2 (R/stock d)
  let ds := sourceDigits A R
  let t := List.replicate W false
  have hD : d≤L := Nat.findGreatest_le _
  have hlen : ds.length=d := by simp only [ds,sourceDigits,List.length_reverse,trace_length,d]
  have hS := RecipeRecordStreamMachine.physical_record_stream L R e ds (show ds.length≤L by rwa [hlen]) t
    (List.length_replicate ..)
  have hRecipe : List.replicate e Factor.two++RecipeGreedyTraceMachine.expand 0 ds.reverse=recipe A R := by
    simpa only [ds,sourceDigits,List.reverse_reverse,e,d] using RectangleGreedyTraceMachine.width_trace_recipe A R
  rw [hRecipe] at hS
  let t' := List.replicate (W+1) false
  have htS : t++[false]=t' := by exact (List.replicate_succ' ..).symm
  rw [htS] at hS
  let jv := List.replicate ds.length ()
  let u := List.replicate (W+1) ()
  let source := TensorStreamGenerator.input W (recipe A R)
  have H1 := emit_lift p _ _ _ hS
  have e1 : step (.emit p (.suffix u (.done jv t' source)))=
    .literal p jv u source (SpanWordTransformMachine.start (.literal 1) t') := rfl
  have hLit := SpanWordTransformMachine.literal_input 1 t'
  simp only [t',List.length_replicate] at hLit
  have H2 := literal_lift p jv u source _ _ _ hLit
  let parked : Saved := ⟨p,jv,t',u⟩
  have e2 : step (.literal p jv u source ⟨.done,t',[],[],bits (W+1) 1⟩)=
    .prepare parked (TensorStreamGenerator.start W (recipe A R)) := rfl
  have hfit : width (recipe A R)<2^(W+1) := ((recipe_fits A R hR).trans_lt (capWidth L R)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  obtain ⟨k',hk',eq⟩ := TensorStreamGenerator.generates_prepared (w := W) (recipe A R) hfit
  have hpre : Within (TensorStreamGenerator.prefixCharge W (recipe A R)+1)
      (.prepare parked (TensorStreamGenerator.start W (recipe A R)))
      (.prepare parked ⟨.done,[],⟨.done,[],[],bits (W+1) (width (recipe A R)),[],[],
        MultiplicationMachine.cleanInner⟩,TensorStreamMachine.prepared W (recipe A R)⟩) :=
    ⟨k',hk',by rw [prepare_run,eq]⟩
  have H := join (join (join (join H1 (one e1)) H2) (one e2)) hpre
  have hP : RecipeRecordStreamMachine.price W e ds+1+SpanWordTransformMachine.price (W+1)+1+
      (TensorStreamGenerator.prefixCharge W (recipe A R)+1)=emitPrice A R := by
    unfold emitPrice
    change _=RecipeRecordStreamMachine.price W e ds+1+SpanWordTransformMachine.price (W+1)+1+
      TensorStreamGenerator.prefixCharge W (recipe A R)+1
    omega
  rw [hP] at H
  simpa only [parked,jv,hlen] using H

set_option maxRecDepth 2048 in
set_option maxHeartbeats 650000 in
theorem physical_raw_prepared {A w m n rank q i j : ℕ}
    (hm : m<2^w) (hn : n<2^w) (hk : rank<2^w)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    let R := Query.cap (min m n-rank+1)
    let W := W (lastLevel A R+1) R
    ∃ k≤price A w R, ∃ s,
      run k (start (List.replicate (A+1) ()) w m n rank q i j)=
        .prepare s ⟨.done,[],⟨.done,[],[],bits (W+1) (width (recipe A R)),[],[],MultiplicationMachine.cleanInner⟩,
          TensorStreamMachine.prepared W (recipe A R)⟩ ∧
      s.template=List.replicate (W+1) false ∧ s.p.cap=bits W R ∧ s.p.order=bits W (width (recipe A R)) := by
  let R := Query.cap (min m n-rank+1)
  let L := lastLevel A R+1
  let W := Binary.W L R
  let d := depth A R
  let e := Nat.log 2 (R/stock d)
  let ds := sourceDigits A R
  let t := List.replicate W false
  let r := bits W R
  let order := bits W (width (recipe A R))
  let raw := RectangleGreedyTraceMachine.start (List.replicate (A+1) ()) w m n rank q i j
  obtain ⟨k,hk,p,f,he,hu,hj',ht',hr',hf'⟩ := RectangleGreedyTraceMachine.physical_raw_trace (A := A) (q := q) hm hn hk hi hj hL
  obtain ⟨i',hi',q'⟩ := raw_lift k raw _ he
  let p' : Parked := ⟨moved p,f.level,f.cap,f.product⟩
  have H0 : Within (RectangleGreedyTraceMachine.price A w R) (start (List.replicate (A+1) ()) w m n rank q i j)
      (.raw (.trace p (.done f ds))) := ⟨i',hi'.trans hk,q'⟩
  have e0 : step (.raw (.trace p (.done f ds)))=
    .emit p' (RecipeRecordStreamMachine.start (List.replicate e ()) ds t) := by
    change Config.emit p' (RecipeRecordStreamMachine.start p.init.count ds f.template)=_
    rw [hu,ht']
  have hR : 0<R := (le_cap_iff (r := 1) (by omega)).mpr (by omega)
  have hP := physical_prepare_recipe A R hR p'
  obtain ⟨l,hl,el⟩ := join (join H0 (one e0)) hP
  exact ⟨l,hl,_,el,rfl,hr',hf'⟩

end Patience.Orders.Query.RectanglePreparedTensorMachine
