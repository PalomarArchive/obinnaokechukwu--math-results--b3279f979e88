module
public import Patience.OrdersProductGateFrame

/-! # Physical stored coefficient call, retaining originals and unary index
Both mode bits follow lower / monic exactly. The call stops at the
existing site controller's lookup handoff; no equality is done here. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.StoredConvolutionFrame

open Patience.Orders
open ProductGateFrame

open TernaryConvolutionInput in
theorem convolution_exact {a b : ℕ} (u : Word a) (v : Word b) (ml mr : Bool) (t : ℕ) :
    ∃ k≤10*(t+1)+7,
      run k (start ml mr (TernaryIterator.encode u) (TernaryIterator.encode v)
        (List.replicate (t+1) ()) (List.replicate (t+1) ())) =
      convolutionEnd (TernaryIterator.encode u) (TernaryIterator.encode v) (t+1)
        (Gates.coeffRun (fun i => if ml then monicCoeff u i else lower u i)
          (fun i => if mr then monicCoeff v i else lower v i) t (t+1)).1 := by
  let xs := TernaryIterator.encode u
  let ys := TernaryIterator.encode v
  let n := t+1
  let c := start ml mr xs ys (List.replicate n ()) (List.replicate n ())
  let lx : TernaryConvolutionStream.Config := ⟨.done,xs.drop n,[],[],TernaryConvolutionStream.selected ml xs n⟩
  let ry : TernaryConvolutionStream.Config := ⟨.done,ys.drop n,[],(TernaryConvolutionStream.selected mr ys n).reverse,[]⟩
  obtain ⟨j,hj,ej⟩ := buildLeft (5*n+2) c lx rfl (TernaryConvolutionStream.forward_run ml xs n) rfl
  let cl := {c with left := lx, stage := .buildRight}
  obtain ⟨k,hk,ek⟩ := buildRight (3*n+1) cl ry rfl (TernaryConvolutionStream.backward_run mr ys n) rfl
  refine ⟨j+k+(2*n+2),by dsimp [n] at *; omega,?_⟩
  change run (j+k+(2*n+2)) c=_
  rw [run_add (j+k) (2*n+2),run_add j k,ej]
  change run (2*n+2) (run k cl)=_
  rw [ek]
  let cr := {cl with right := ry, stage := .accumulate}
  change run (2*n+2) cr=_
  rw [accumulator_storage (2*n+2) cr (by rfl)]
  have h : TernaryConvolutionMachine.run (2*n+2) (accView cr) =
      ⟨.done,[],[],[(Gates.coeffRun (fun i => if ml then monicCoeff u i else lower u i)
          (fun i => if mr then monicCoeff v i else lower v i) t (t+1)).1]⟩ := by
    change TernaryConvolutionMachine.run (2*n+2) (TernaryConvolutionMachine.start
      (TernaryConvolutionStream.selected ml xs n) (TernaryConvolutionStream.selected mr ys n).reverse)=_
    dsimp only [xs,ys,n]
    rw [TernaryConvolutionStream.selected_word,reverse_selected]
    simp only [TernaryConvolutionStream.coefficient_word]
    exact TernaryConvolutionMachine.coefficient_stream (fun i => if ml then monicCoeff u i else lower u i)
          (fun i => if mr then monicCoeff v i else lower v i) t
  rw [h]
  rfl

open ProductGateMachine in
def callStart (ml mr : Bool) (ws xs ys : List K) (index : List Unit) : Config :=
  {start ws xs ys index with conv := TernaryConvolutionInput.start ml mr [] [] [] []}

open ProductGateMachine in
def callEnd (ws xs ys : List K) (index : List Unit) (z : K) : Config :=
  ⟨.lookup,⟨.done,false,xs,[],xs.drop (index.length+1),[]⟩,
    ⟨.done,false,ys,[],ys.drop (index.length+1),[]⟩,⟨.done,true,index,[],[],[]⟩,
    ⟨.accumulate,⟨.done,[],[],[],[]⟩,⟨.done,[],[],[],[]⟩,.done,[z]⟩,
    TernaryLookupMachine.start true ws [],[]⟩

open ProductGateMachine in
theorem call_exact {a b : ℕ} (u : Word a) (v : Word b) (ml mr : Bool)
    (ws : List K) (t : ℕ) :
    ∃ k≤5*(a+b)+16*t+29,
      run k (callStart ml mr ws (TernaryIterator.encode u) (TernaryIterator.encode v)
        (List.replicate t ())) =
      callEnd ws (TernaryIterator.encode u) (TernaryIterator.encode v) (List.replicate t ())
        (Gates.coeffRun (fun i => if ml then monicCoeff u i else lower u i)
          (fun i => if mr then monicCoeff v i else lower v i) t (t+1)).1 := by
  let xs := TernaryIterator.encode u
  let ys := TernaryIterator.encode v
  let I := List.replicate t ()
  let c := callStart ml mr ws xs ys I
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
  let x := (Gates.coeffRun (fun i => if ml then monicCoeff u i else lower u i)
    (fun i => if mr then monicCoeff v i else lower v i) t (t+1)).1
  obtain ⟨r,hr,er⟩ := convolution_exact u v ml mr t
  let dst := convolutionEnd xs ys (t+1) x
  obtain ⟨p,hp,ep⟩ := prepare_convolution r c4 dst rfl (by exact ⟨rfl,rfl,rfl,rfl⟩) er rfl rfl
  let c5 := {convolutionWrite c4 dst with phase := .lookup}
  have finish : c5=callEnd ws xs ys I x := by
    have eI : I.length=t := List.length_replicate
    simp only [callEnd,eI]
    rfl
  refine ⟨j+k+l+2+p,?_ ,?_⟩
  · have hxs : xs.length=a := TernaryIterator.encode_length u
    have hys : ys.length=b := TernaryIterator.encode_length v
    have hI : I.length=t := List.length_replicate
    omega
  · change run (j+k+l+2+p) c=callEnd ws xs ys I x
    rw [run_add (j+k+l+2) p,run_add (j+k+l) 2,run_add (j+k) l,run_add j k,ej]
    change run p (run 2 (run l (run k c1)))=_
    rw [ek]
    change run p (run 2 (run l c2))=_
    rw [el]
    change run p (run 2 c3)=_
    rw [e4,ep]
    exact finish


open ProductGateMachine in
def handoff (g : Config) : Prop := g.phase=.lookup ∧ g.lookup.pc=.seek true ∧
  g.lookup.word=[] ∧ g.lookup.work=[]

instance (g : ProductGateMachine.Config) : Decidable (handoff g) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private def lookupLater : TernaryLookupMachine.Control → Prop
  | .skip _ | .peek _ | .discardIndex | .restore _ | .emit _ | .done => True
  | _ => False

private def phaseLater : ProductGateMachine.Phase → Prop
  | .loadProduct | .loadTarget _ | .emit _ | .done | .mismatch => True
  | _ => False

open ProductGateMachine in
private def passed (g : Config) : Prop :=
  (g.phase=.lookup ∧ g.lookup.word=[] ∧ g.lookup.work=[] ∧ lookupLater g.lookup.pc) ∨
    phaseLater g.phase

open ProductGateMachine in
private theorem later_lookup (c : TernaryLookupMachine.Config) (h : lookupLater c.pc)
    (hw : c.word=[]) (hs : c.work=[]) (hn : c.pc≠.done) :
    let s := TernaryLookupMachine.step c
    s.word=[] ∧ s.work=[] ∧ lookupLater s.pc := by
  cases hp : c.pc <;> simp_all [lookupLater,TernaryLookupMachine.step]
  cases c.index <;> simp

open ProductGateMachine in
private theorem step_passed (g : Config) (h : passed g) : passed (step g) := by
  rcases h with h|h
  · rcases h with ⟨hp,hw,hs,hl⟩
    by_cases hd : g.lookup.pc=.done
    · simp [passed,step,hp,hd,phaseLater]
    · have e := later_lookup (lookupView g) hl hw hs hd
      simp only [passed,step,hp,ite_eq_right hd]
      exact Or.inl ⟨hp,e.1,e.2.1,e.2.2⟩
  · cases hp : g.phase <;> simp_all [phaseLater,step,passed]
    · cases g.conv.output <;> simp
    · cases g.lookup.output <;> simp

open ProductGateMachine in
private theorem handoff_step_passed (g : Config) (h : handoff g) : passed (step g) := by
  rcases h with ⟨hp,he,hw,hs⟩
  have hn : g.lookup.pc≠.done := by rw [he]; decide
  simp only [passed,step,hp,ite_eq_right hn]
  left
  refine ⟨hp,?_,?_,?_⟩
  all_goals
    have h' : (lookupView g).pc=.seek true := he
    unfold lookupWrite
    simp only [TernaryLookupMachine.step,h']
    cases e : g.index.source <;> simp [lookupView,hw,hs,e,lookupLater]

open ProductGateMachine in
private theorem passed_ne_handoff (g : Config) (h : passed g) : ¬handoff g := by
  rintro ⟨hp,he,_,_⟩
  rcases h with h|h <;> simp_all [phaseLater,lookupLater]

open ProductGateMachine in
private theorem run_passed (n : ℕ) (g : Config) (h : passed g) : passed (run n g) := by
  induction n generalizing g with
  | zero => exact h
  | succ n ih => exact ih _ (step_passed _ h)

open ProductGateMachine in
/-- A canonical handoff can be attained only at first arrival: stepping
from it would advance the now-empty lookup word to its next phase, which
cannot produce a second handoff with the initial lookup controller. -/
theorem handoff_first (n : ℕ) (g : Config) (h : handoff g) (h' : handoff (run n g)) :
    n=0 := by
  cases n with
  | zero => rfl
  | succ n =>
    exact (passed_ne_handoff _ (run_passed n _ (handoff_step_passed _ h)) h').elim

end Patience.Orders.FieldSearch.StoredConvolutionFrame
