module
public import Patience.OrdersSplitFactorRowMachine

/-! # Compute the physical factor degree difference by simultaneous traversal -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SplitFactorRowMachine

theorem setWords_self (c : Config) : setWords c (wordW c) (wordU c) (wordV c)=c := by
  cases c with
  | mk p sc i sw su si b o =>
    cases sc with
    | mk sp ix r ss g sa so =>
      cases g with | mk gp u v gi cv l go => cases u; cases v; cases l; rfl

theorem skip_prefix (pre us rest : List K) (c : Config) (h : pre.length=us.length) :
    run (4*us.length+1) {setWords c (pre++rest) us (wordV c) with phase := .seedSkip} =
      {setWords c rest [] (wordV c) with
        phase := .seedRest
        workW := pre.reverse++c.workW
        workU := us.reverse++c.workU} := by
  induction us generalizing pre c with
  | nil =>
    have hp : pre=[] := by simpa using h
    subst pre
    rfl
  | cons u us ih =>
    cases pre with
    | nil => simp at h
    | cons x pre =>
      have hl : pre.length=us.length := by simpa using h
      rw [List.length_cons,show 4*(us.length+1)+1=4+(4*us.length+1) by omega,run_add]
      let c' := {c with workW := x::c.workW, workU := u::c.workU}
      change run (4*us.length+1) {setWords c' (pre++rest) us (wordV c') with phase := .seedSkip}=_
      rw [ih _ _ hl]
      simp [c',setWords,wordV,List.reverse_cons,List.append_assoc]

theorem zero_tail (xs : List K) (c : Config) :
    run (3*xs.length+1) {setWords c xs (wordU c) (wordV c) with phase := .seedRest} =
      {setWords c [] (wordU c) (List.replicate xs.length 0++wordV c) with
        phase := .restoreW
        workW := xs.reverse++c.workW} := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,run_add]
    let c' := {setV c (0::wordV c) with workW := x::c.workW}
    change run (3*xs.length+1) {setWords c' xs (wordU c') (wordV c') with phase := .seedRest}=_
    rw [ih]
    have eq : List.replicate xs.length 0++0::wordV c =
        List.replicate (xs.length+1) 0++wordV c := by
      conv_rhs => rw [List.replicate_add]
      simp
    simp only [c',setV,setWords,wordU,wordV] at eq ⊢
    rw [eq]
    simp [List.reverse_cons,List.append_assoc]

theorem restore_w (xs : List K) (c : Config) :
    run (2*xs.length+1) {c with phase := .restoreW,workW := xs} =
      {setW c (xs.reverse++wordW c) with phase := .restoreU,workW := []} := by
  induction xs generalizing c with
  | nil =>
    have e : setW c (wordW c)=c := setWords_self c
    simp [run,step,e]
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) {setW c (x::wordW c) with phase := .restoreW,workW := xs}=_
    rw [ih]
    simp [setW,setWords,wordW,wordU,wordV,List.reverse_cons,List.append_assoc]

theorem restore_u (xs : List K) (c : Config) :
    run (2*xs.length+1) {c with phase := .restoreU,workU := xs} =
      {setU c (xs.reverse++wordU c) with phase := .test,workU := []} := by
  induction xs generalizing c with
  | nil =>
    have e : setU c (wordU c)=c := setWords_self c
    simp [run,step,e]
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,run_add]
    change run (2*xs.length+1) {setU c (x::wordU c) with phase := .restoreU,workU := xs}=_
    rw [ih]
    simp [setU,setWords,wordW,wordU,wordV,List.reverse_cons,List.append_assoc]

theorem seed_input (ws us : List K) (h : us.length≤ws.length) :
    ∃ n≤8*ws.length+4,
      run n (start ws us)=testReady ws us (List.replicate (ws.length-us.length) 0) true := by
  let pre := ws.take us.length
  let rest := ws.drop us.length
  have hpre : pre.length=us.length := by simp [pre,Nat.min_eq_left h]
  have hrest : rest.length=ws.length-us.length := List.length_drop
  have hsplit : pre++rest=ws := List.take_append_drop ..
  let c := start [] []
  let c1 := {setWords c rest [] [] with phase := .seedRest,workW := pre.reverse,workU := us.reverse}
  let c2 := {setWords c [] [] (List.replicate rest.length 0) with
    phase := .restoreW, workW := ws.reverse, workU := us.reverse}
  let c3 := {setWords c ws [] (List.replicate rest.length 0) with phase := .restoreU,workU := us.reverse}
  have e1 : run (4*us.length+1) (start ws us)=c1 := by
    have e := skip_prefix pre us rest c hpre
    rw [hsplit] at e
    have hw : c.workW=[] := rfl
    have hu : c.workU=[] := rfl
    simp only [hw,hu,List.append_nil] at e
    exact e
  have e2 : run (3*rest.length+1) c1=c2 := by
    let c' := {c with workW := pre.reverse,workU := us.reverse}
    have e := zero_tail rest c'
    have hu : wordV c'=[] := rfl
    simp only [hu,List.append_nil] at e
    change run (3*rest.length+1) c1={c2 with workW := rest.reverse++pre.reverse} at e
    rw [←List.reverse_append,hsplit] at e
    exact e
  have e3 : run (2*ws.length+1) c2=c3 := by
    have e := restore_w ws.reverse (setWords {c with workU := us.reverse} [] [] (List.replicate rest.length 0))
    rw [List.length_reverse,List.reverse_reverse] at e
    have hword : wordW (setWords {c with workU := us.reverse} [] [] (List.replicate rest.length 0))=[] := rfl
    rw [hword,List.append_nil] at e
    exact e
  have e4 : run (2*us.length+1) c3=testReady ws us (List.replicate rest.length 0) true := by
    have e := restore_u us.reverse (setWords c ws [] (List.replicate rest.length 0))
    rw [List.length_reverse,List.reverse_reverse] at e
    have hword : wordU (setWords c ws [] (List.replicate rest.length 0))=[] := rfl
    rw [hword,List.append_nil] at e
    exact e
  refine ⟨(4*us.length+1)+(3*rest.length+1)+(2*ws.length+1)+(2*us.length+1),by omega,?_⟩
  rw [run_add _ (2*us.length+1),run_add ((4*us.length+1)+(3*rest.length+1)) (2*ws.length+1),
    run_add (4*us.length+1) (3*rest.length+1),e1,e2,e3,e4,hrest]

end Patience.Orders.FieldSearch.SplitFactorRowMachine
