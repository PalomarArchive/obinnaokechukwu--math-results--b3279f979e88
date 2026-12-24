module
public import Patience.OrdersSpanMachine

/-! # Exact bit-stack payoff for the simple rectangle branches
The caller supplies which literal source branch was selected. A padded
zero row creates encoded zeros; a padded column selects the original q
bank without copying; the small square uses both actual inequalities
in the source eqRun and masks the encoded q. All literal input words
are preserved. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleFallbackMachine

open Patience.Orders.Binary

abbrev Word := List Bool
abbrev Compare := PreservedCompareMachine.Config
abbrev Mask := SpanWordTransformMachine.Config

inductive Mode | zero | value | identity
deriving DecidableEq, Repr, Fintype

inductive Config
  | start (m : Mode) (i j q : Word)
  | first (q : Word) (c : Compare)
  | second (q : Word) (firstGE : Bool) (c : Compare)
  | mask (i j : Word) (c : Mask)
  | doneValue (i j q : Word)
  | doneMask (i j q out : Word)
deriving DecidableEq, Repr

abbrev Control := Mode ⊕ (PreservedCompareMachine.Phase ⊕
  ((Bool × PreservedCompareMachine.Phase) ⊕ (SpanWordTransformMachine.Phase ⊕ Bool)))

def control : Config → Control
  | .start m .. => .inl m
  | .first _ c => .inr (.inl c.pc)
  | .second _ b c => .inr (.inr (.inl (b,c.pc)))
  | .mask _ _ c => .inr (.inr (.inr (.inl c.pc)))
  | .doneValue .. => .inr (.inr (.inr (.inr true)))
  | .doneMask .. => .inr (.inr (.inr (.inr false)))

def step : Config → Config
  | .start .zero i j q => .mask i j (SpanWordTransformMachine.start (.mask false) q)
  | .start .value i j q => .doneValue i j q
  | .start .identity i j q => .first q (PreservedCompareMachine.start i j)
  | .first q c =>
    match c with
    | ⟨.done b,l,r,[],[]⟩ => .second q b (PreservedCompareMachine.start r l)
    | _ => .first q (PreservedCompareMachine.step c)
  | .second q a c =>
    match c with
    | ⟨.done b,r,l,[],[]⟩ => .mask l r (SpanWordTransformMachine.start (.mask (a && b)) q)
    | _ => .second q a (PreservedCompareMachine.step c)
  | .mask i j c =>
    match c with
    | ⟨.done,q,[],[],out⟩ => .doneMask i j q out
    | _ => .mask i j (SpanWordTransformMachine.step c)
  | .doneValue i j q => .doneValue i j q
  | .doneMask i j q out => .doneMask i j q out

def result : Config → Option Word
  | .doneValue _ _ q => some q
  | .doneMask _ _ _ out => some out
  | _ => none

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

theorem one {c d : Config} (h : step c=d) : Within 1 c d := ⟨1,le_rfl,h⟩

def comparePhase (q : Word) (first : Option Bool) (c : Compare) : Config :=
  match first with
  | none => .first q c
  | some b => .second q b c

theorem compare_lift (q : Word) (b : Option Bool) (n : ℕ) (x y : Compare)
    (h : PreservedCompareMachine.run n x=y) :
    Within n (comparePhase q b x) (comparePhase q b y) := by
  induction n generalizing x with
  | zero =>
    change x=y at h
    subst y
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    by_cases hb : ∃ r, x.pc=.done r
    · obtain ⟨r,hr⟩ := hb
      rw [RectangleFrontMachine.comparator_done _ x r hr] at h
      subst y
      exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨k,hk,e⟩ := ih (PreservedCompareMachine.step x) h
      have he : step (comparePhase q b x)=comparePhase q b (PreservedCompareMachine.step x) := by
        rcases x with ⟨pc,l,r,s,t⟩
        cases b <;> cases pc <;> first | rfl | exact False.elim (hb ⟨_,rfl⟩)
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

theorem mask_stable (n : ℕ) (c : Mask) (h : c.pc=.done) :
    SpanWordTransformMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [SpanWordTransformMachine.run,SpanWordTransformMachine.step,h] using ih

theorem mask_lift (i j : Word) (n : ℕ) (x y : Mask)
    (h : SpanWordTransformMachine.run n x=y) : Within n (.mask i j x) (.mask i j y) := by
  induction n generalizing x with
  | zero =>
    change x=y at h
    subst y
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    by_cases hb : x.pc=.done
    · rw [mask_stable _ x hb] at h
      subst y
      exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨k,hk,e⟩ := ih (SpanWordTransformMachine.step x) h
      have he : step (.mask i j x)=.mask i j (SpanWordTransformMachine.step x) := by
        rcases x with ⟨pc,src,s,rev,out⟩
        cases pc <;> first | rfl | exact False.elim (hb rfl)
      exact ⟨k+1,by omega,by simpa only [run,he] using e⟩

private theorem bits_zero (w : ℕ) : bits w 0=List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [bits,List.replicate_succ] using congrArg (false::·) ih

theorem physical_zero (w i j q : ℕ) :
    Within (7*w+5) (.start .zero (bits w i) (bits w j) (bits w q))
      (.doneMask (bits w i) (bits w j) (bits w q) (bits w 0)) := by
  have h := SpanWordTransformMachine.mask_input false (bits w q)
  simp only [bits_length,Bool.false_eq_true,ite_false,←bits_zero] at h
  have ha := mask_lift (bits w i) (bits w j) _ _ _ h
  have he : step (.start .zero (bits w i) (bits w j) (bits w q))=
      .mask (bits w i) (bits w j) (SpanWordTransformMachine.start (.mask false) (bits w q)) := rfl
  have hf : step (.mask (bits w i) (bits w j) ⟨.done,bits w q,[],[],bits w 0⟩)=
      .doneMask (bits w i) (bits w j) (bits w q) (bits w 0) := rfl
  rw [show 7*w+5=1+SpanWordTransformMachine.price w+1 by unfold SpanWordTransformMachine.price; omega]
  exact join (join (one he) ha) (one hf)

theorem physical_value (w i j q : ℕ) :
    Within 1 (.start .value (bits w i) (bits w j) (bits w q))
      (.doneValue (bits w i) (bits w j) (bits w q)) := one rfl

theorem physical_identity (w i j q : ℕ) :
    Within (23*w+13) (.start .identity (bits w i) (bits w j) (bits w q))
      (.doneMask (bits w i) (bits w j) (bits w q) (bits w (if (eqRun w i j).1 then q else 0))) := by
  let x := bits w i
  let y := bits w j
  let v := bits w q
  let a := (conditional w i j).1.2
  let b := (conditional w j i).1.2
  let r := (eqRun w i j).1
  have hr : r=(a && b) := rfl
  have h0 : step (.start .identity x y v)=.first v (PreservedCompareMachine.start x y) := rfl
  have h1 := compare_lift v none _ _ _ (PreservedCompareMachine.physical_conditional w i j)
  have h2 : step (.first v ⟨.done a,x,y,[],[]⟩)=.second v a (PreservedCompareMachine.start y x) := rfl
  have h3 := compare_lift v (some a) _ _ _ (PreservedCompareMachine.physical_conditional w j i)
  have h4 : step (.second v a ⟨.done b,y,x,[],[]⟩)=.mask x y (SpanWordTransformMachine.start (.mask r) v) := rfl
  have h5 := SpanWordTransformMachine.mask_input r v
  have hl : v.length=w := bits_length _ _
  rw [hl,←bits_zero] at h5
  have hz : (if r then v else bits w 0)=bits w (if r then q else 0) := by cases r <;> rfl
  rw [hz] at h5
  have h6 := mask_lift x y _ _ _ h5
  have h7 : step (.mask x y ⟨.done,v,[],[],bits w (if r then q else 0)⟩)=
      .doneMask x y v (bits w (if r then q else 0)) := rfl
  rw [show 23*w+13=1+PreservedCompareMachine.price w+1+PreservedCompareMachine.price w+
    1+SpanWordTransformMachine.price w+1 by unfold PreservedCompareMachine.price SpanWordTransformMachine.price; omega]
  exact join (join (join (join (join (join (one h0) h1) (one h2)) h3) (one h4)) h6) (one h7)

def branch (rowIn colIn large : Bool) : Option Mode :=
  if rowIn then if colIn then (if large then none else some .identity) else some .value
  else some .zero

theorem selected_fallback {w A m n rank q i j : ℕ} (hi : i<2^w) (hj : j<2^w)
    {mode : Mode} (hm : branch (decide (i<min m n)) (decide (j<min m n))
      (decide (23≤min m n-rank+1))=some mode) :
    ∃ ticks≤23*w+13,
      result (run ticks (.start mode (bits w i) (bits w j) (bits w q)))=
        some (bits w (rectPayoff A m n rank q i j)) := by
  by_cases hl : i<min m n
  · by_cases hr : j<min m n
    · by_cases ht : 23≤min m n-rank+1
      · simp [branch,hl,hr,ht] at hm
      · have he : mode=.identity := by simpa [branch,hl,hr,ht,eq_comm] using hm
        subst mode
        obtain ⟨k,hk,h⟩ := physical_identity w i j q
        simp only [eqRun_spec hi hj] at h
        refine ⟨k,hk,?_⟩
        rw [h]
        simp only [rectPayoff,hl,hr,ite_true,small_square A (min m n) rank q i j (by omega),result,decide_eq_true_eq]
    · have he : mode=.value := by simpa [branch,hl,hr,eq_comm] using hm
      subst mode
      obtain ⟨k,hk,h⟩ := physical_value w i j q
      exact ⟨k,by omega,by simp [rectPayoff,hl,hr,h,result]⟩
  · have he : mode=.zero := by simpa [branch,hl,eq_comm] using hm
    subst mode
    obtain ⟨k,hk,h⟩ := physical_zero w i j q
    exact ⟨k,by omega,by simp [rectPayoff,hl,h,result]⟩

end Patience.Orders.Query.RectangleFallbackMachine
