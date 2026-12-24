module
public import Patience.OrdersConditionalTM2

/-! # Count the actual Mathlib stack-to-tape compiler shuttle
Quantitative companions to Mathlib's tr_respects_aux₁/aux₂/aux₃ for the
pinned TM2to1 compiler. Go and return are actual unit TM1 transitions and
the stack action is the existing finite TM1 statement. No unchecked
atomic stack operation is charged as a tape step. -/
@[expose] public section
namespace Patience.Orders.Binary.CountedTapeShuttle

open Function Turing Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)

variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
abbrev Program (Γ : K → Type) (Λ σ : Type) := Λ → TM2.Stmt Γ Λ σ
abbrev TapeCfg (Γ : K → Type) (Λ σ : Type) :=
  TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ

def tape (L : ListBlank (∀ k, Option (Γ k))) : Tape (Γ' K Γ) :=
  Tape.mk' ∅ (addBottom L)

def goState {k : K} (o : StAct K Γ σ k) (q : TM2.Stmt Γ Λ σ)
    (v : σ) (L : ListBlank (∀ k, Option (Γ k))) (n : ℕ) : TapeCfg Γ Λ σ :=
  ⟨some (.go k o q),v,(Tape.move Dir.right)^[n] (tape L)⟩

def retState (q : TM2.Stmt Γ Λ σ) (v : σ) (L : ListBlank (∀ k, Option (Γ k))) (n : ℕ) :
    TapeCfg Γ Λ σ :=
  ⟨some (.ret q),v,(Tape.move Dir.right)^[n] (tape L)⟩

theorem go_counted (M : Program Γ Λ σ) {k} (o : StAct K Γ σ k) (q : TM2.Stmt Γ Λ σ)
    (v : σ) {S : List (Γ k)} {L : ListBlank (∀ k, Option (Γ k))}
    (hL : L.map (proj k)=ListBlank.mk (S.map some).reverse) (n : ℕ) (hn : n≤S.length) :
    Ticks (TM1.step (tr M)) n (goState o q v L 0) (goState o q v L n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have there := ih (by omega)
    have one : TM1.step (tr M) (goState o q v L n)=some (goState o q v L (n+1)) := by
      unfold goState tape
      rw [iterate_succ_apply']
      simp only [TM1.step,TM1.stepAux,tr,Tape.mk'_nth_nat,Tape.move_right_n_head,addBottom_nth_snd]
      rw [stk_nth_val _ hL,List.getElem?_eq_getElem]
      · rfl
      · rwa [List.length_reverse]
    have joined := ticks_join there (ticks_one one)
    exact joined

theorem ret_counted (M : Program Γ Λ σ) (q : TM2.Stmt Γ Λ σ) (v : σ)
    (L : ListBlank (∀ k, Option (Γ k))) (n : ℕ) :
    Ticks (TM1.step (tr M)) n (retState q v L n) (retState q v L 0) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have one : TM1.step (tr M) (retState q v L (n+1))=some (retState q v L n) := by
      unfold retState tape
      simp only [TM1.step,Option.some.injEq]
      rw [tr,TM1.stepAux,Tape.move_right_n_head,Tape.mk'_nth_nat,addBottom_nth_succ_fst,
        TM1.stepAux,iterate_succ',Function.comp_apply,Tape.move_right_left]
      rfl
    exact .cons one ih

omit [DecidableEq K] in
theorem stack_write_length {k : K} (s : σ) (l : List (Γ k)) (a : StAct K Γ σ k) :
    (stWrite s l a).length≤l.length+1 := by
  cases a <;> simp [stWrite]
  cases l <;> simp

theorem one_stack_action (M : Program Γ Λ σ) {k : K} (o : StAct K Γ σ k) (q : TM2.Stmt Γ Λ σ)
    {v : σ} {S : ∀ k, List (Γ k)} {L : ListBlank (∀ k, Option (Γ k))}
    (hL : ∀ k, L.map (proj k)=ListBlank.mk ((S k).map some).reverse) :
    let S' := update S k (stWrite v (S k) o)
    let v' := stVar v (S k) o
    ∃ L' : ListBlank (∀ k, Option (Γ k)),
      (∀ k, L'.map (proj k)=ListBlank.mk ((S' k).map some).reverse) ∧
      Ticks (TM1.step (tr M)) ((S k).length+1+(S' k).length+1)
        (TM1.stepAux (trNormal (stRun o q)) v (tape L))
        (TM1.stepAux (trNormal q) v' (tape L')) := by
  intro S' v'
  let n := (S k).length
  let n' := (S' k).length
  obtain ⟨L',hL',hact⟩ := tr_respects_aux₂ (q:=TM1.Stmt.goto (fun _ _ => .ret q)) hL o
  have H0 := go_counted M o q v (hL k) n le_rfl
  have H1 : TM1.step (tr M) (goState o q v L n)=some (retState q v' L' n') := by
    unfold goState retState tape
    simp only [TM1.step,Option.some.injEq]
    rw [tr,TM1.stepAux,Tape.move_right_n_head,Tape.mk'_nth_nat,addBottom_nth_snd,stk_nth_val _ (hL k)]
    rw [List.getElem?_eq_none (by rw [List.length_reverse])]
    exact hact
  have H2 := ret_counted M q v' L' n'
  have H3 : TM1.step (tr M) (retState q v' L' 0)=some (TM1.stepAux (trNormal q) v' (tape L')) := by
    simp only [retState,iterate_zero_apply,TM1.step,tr,TM1.stepAux,tape,Tape.mk'_head,addBottom_head_fst]
    rfl
  have H := ticks_join (ticks_join (ticks_join H0 (ticks_one H1)) H2) (ticks_one H3)
  have hstart : TM1.stepAux (trNormal (stRun o q)) v (tape L)=goState o q v L 0 := by
    rw [trNormal_run];rfl
  exact ⟨L',hL',by simpa only [hstart] using H⟩

end Patience.Orders.Binary.CountedTapeShuttle
