module
public import Patience.OrdersRecipeTraceFrameTM2
public import Patience.OrdersRecipeGreedyTraceMachine

/-! # Actual all-layer source trace

Debit one real remaining-layer token, run the exact complete layer,
physically push its selected digit, and increment the level by one
real token. Alternate operand owners with an injective finite
bank permutation. The original numeric pass and reversed factor
record are the actual machine outputs. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGreedyTraceTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
open RecipeTraceFrameTM2

set_option synthInstance.maxSize 8192 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Core ⊕ Unit))

inductive Phase
  | ready (a : Bool)
  | layer (a : Bool) (q : RecipeGreedyLayerTM2.Phase)
  | advance (a : Bool)
  | done (a : Bool)

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def token (a : Bool) : Alphabet (advanceKey a) := by cases a <;> exact ()

def machine : Phase → Stmt
  | .ready a => .pop (readyKey a) (fun _ u => u.map (fun _ => false)) (.goto (fun
      | none => .done a
      | some _ => .layer a (.front (.suffix (.level .read)))))
  | .layer a (.done m) => .push digitBank (fun _ => m) (.goto (fun _ => .advance (!a)))
  | .layer a q => relocate (layout a) (Phase.layer a) (fun _ => .done a) (RecipeGreedyLayerTM2.machine q)
  | .advance a => .push (advanceKey a) (fun _ => token a) (.goto (fun _ => .ready a))
  | .done a => .load (fun _ => some a) .halt

def initial (a : Bool) (u n : List Unit) (t R C : List Bool) (d : List (Fin 13)) (v : Register) : Cfg :=
  ⟨some (.ready a),v,frame a u n t R C d⟩

def price (B n : ℕ) := n*(B+3)+1

theorem stack_calls (q : Phase) : stackCalls (machine q)≤1 := by
  cases q with
  | layer a q =>
    cases q <;> first | exact le_rfl |
      (simp only [machine,relocate_calls]; exact RecipeGreedyLayerTM2.stack_calls _)
  | ready | advance => exact le_rfl
  | done => exact Nat.zero_le _

private theorem layer_code (a : Bool) (q : RecipeGreedyLayerTM2.Phase) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (RecipeGreedyLayerTM2.machine q) v (project (layout a) s)).l.isSome) :
    machine (.layer a q)=relocate (layout a) (Phase.layer a) (fun _ => .done a) (RecipeGreedyLayerTM2.machine q) := by
  cases q <;> first | rfl | cases h

private theorem pop_frame (a : Bool) (u n : List Unit) (t R C : List Bool) (d : List (Fin 13)) :
    update (frame a u (()::n) t R C d) (readyKey a) ((frame a u (()::n) t R C d (readyKey a)).tail)=
      frame a u n t R C d := by
  funext k
  by_cases h : k=readyKey a
  · subst k;rw [update_self];cases a <;> rfl
  rw [update_of_ne h]
  rcases k with ((((k|k)|k)|k)|k)
  · cases a <;> cases k <;> first | rfl | exact False.elim (h rfl)
  · cases a <;> rfl
  · rcases k with (k|k)
    · cases a <;> rfl
    · cases a <;> cases k <;> rfl
  · cases a <;> cases k <;> rfl
  · rfl

private theorem nil_frame (a : Bool) (u : List Unit) (t R C : List Bool) (d : List (Fin 13)) :
    update (frame a u [] t R C d) (readyKey a) ((frame a u [] t R C d (readyKey a)).tail)=frame a u [] t R C d := by
  cases a <;> exact update_eq_self _ _

private theorem push_frame (a : Bool) (u n : List Unit) (t R C : List Bool) (d : List (Fin 13)) :
    update (frame a u n t R C d) (advanceKey a)
        (token a::frame a u n t R C d (advanceKey a))=frame a (()::u) n t R C d := by
  funext k
  by_cases h : k=advanceKey a
  · subst k;rw [update_self];cases a <;> rfl
  rw [update_of_ne h]
  rcases k with ((((k|k)|k)|k)|k)
  · cases a <;> cases k <;> first | rfl | exact False.elim (h rfl)
  · cases a <;> rfl
  · rcases k with (k|k)
    · cases a <;> rfl
    · cases a <;> cases k <;> rfl
  · cases a <;> cases k <;> rfl
  · rfl

private theorem append_digit (a : Bool) (u n : List Unit) (t R C : List Bool) (d : List (Fin 13)) (m : Fin 13) :
    update (frame a u n t R C d) digitBank (m::d)=frame a u n t R C (m::d) := by
  funext k
  rcases k with (k|k)
  · rw [update_of_ne (by intro h;cases h)]
    rfl
  · cases k
    exact update_self _ _ _

theorem pop_successor (a : Bool) (u n : List Unit) (t R C : List Bool) (d : List (Fin 13)) (v : Register) :
    Ticks (TM2.step machine) 1 (initial a u (()::n) t R C d v)
      ⟨some (.layer a (.front (.suffix (.level .read)))),some false,frame a u n t R C d⟩ := by
  apply ticks_one
  have hs := pop_frame a u n t R C d
  change some (TM2.stepAux (machine (.ready a)) v (frame a u (()::n) t R C d))=_
  unfold machine TM2.stepAux
  rw [hs]
  cases a <;> rfl

theorem pop_empty (a : Bool) (u : List Unit) (t R C : List Bool) (d : List (Fin 13)) (v : Register) :
    Ticks (TM2.step machine) 1 (initial a u [] t R C d v) ⟨some (.done a),none,frame a u [] t R C d⟩ := by
  apply ticks_one
  have hs := nil_frame a u t R C d
  change some (TM2.stepAux (machine (.ready a)) v (frame a u [] t R C d))=_
  unfold machine TM2.stepAux
  rw [hs]
  cases a <;> rfl

theorem push_digit (a : Bool) (m : Fin 13) (u n : List Unit) (t R C : List Bool) (d : List (Fin 13)) (v : Register) :
    Ticks (TM2.step machine) 1 ⟨some (.layer a (.done m)),v,frame (!a) u n t R C d⟩
      ⟨some (.advance (!a)),v,frame (!a) u n t R C (m::d)⟩ := by
  apply ticks_one
  change some (TM2.stepAux (machine (.layer a (.done m))) v (frame (!a) u n t R C d))=_
  unfold machine TM2.stepAux
  rw [show frame (!a) u n t R C d digitBank=d from rfl,append_digit]
  rfl

theorem push_level (a : Bool) (u n : List Unit) (t R C : List Bool) (d : List (Fin 13)) (v : Register) :
    Ticks (TM2.step machine) 1 ⟨some (.advance a),v,frame a u n t R C d⟩
      (initial a (()::u) n t R C d v) := by
  apply ticks_one
  change some (TM2.stepAux (machine (.advance a)) v (frame a u n t R C d))=_
  unfold machine TM2.stepAux
  rw [push_frame]
  rfl

theorem encoded_trace (L R j n c B : ℕ) (t : List Bool) (ht : t.length=W L R)
    (hc : 0<c) (hL : j+n≤L) (h : c*reserve j n≤R)
    (bound : ∀ j k, j+1+k≤L → ∀ m, RecipeGreedyLayerTM2.price (W L R) j k m≤B)
    (d : List (Fin 13)) (a : Bool) (v : Register) :
    let w := W L R
    ∃ k≤price B n, ∃ e : Bool,
      Ticks (TM2.step machine) k
        (initial a (List.replicate j ()) (List.replicate n ()) t (bits w R) (bits w c) d v)
        ⟨some (.done e),none,frame e (List.replicate (j+n) ()) [] t (bits w R)
          (bits w (pass R n j c)) ((RecipeGreedyTraceMachine.trace R n j c).reverse++d)⟩ := by
  let w := W L R
  let R' := bits w R
  induction n generalizing j c d a v with
  | zero =>
    exact ⟨1,by simp [price],a,pop_empty a (List.replicate j ()) t R' (bits w c) d v⟩
  | succ n ih =>
    let J := List.replicate j ()
    let N := List.replicate n ()
    let C := bits w c
    let sv := reserve (j+1) n
    obtain ⟨m,i,hi,r,I,hm⟩ := RecipeGreedyLayerTM2.encoded_layer L R c j n t ht hc (by omega) h (some false)
    let e := exchange j m.val
    let O := bits w (c*e)
    let q := frame a J N t R' C d
    have first := pop_successor a J N t R' C d v
    have H0 : Related (layout a) (Phase.layer a) (fun _ => .done a)
        (RecipeGreedyLayerTM2.initial J N t R' C (some false))
        (⟨some (.layer a (.front (.suffix (.level .read)))),some false,q⟩ : Cfg) :=
      ⟨rfl,rfl,input_view a J N t R' C d (some false)⟩
    obtain ⟨g,G,GP,GF⟩ := StackActiveRelocate.active_to_next (layout a) (Phase.layer a) (fun _ => .done a)
      RecipeGreedyLayerTM2.machine machine (layer_code a) I H0
    have hd : g digitBank=d := GF _ (by intro k h;cases h)
    have hg : g=frame (!a) J N t R' O d := frame_transport GP hd
    rw [hg] at G
    have addD := push_digit a m J N t R' O d r
    have addJ := push_level (!a) J N t R' O (m::d) r
    have hbase : c*baseFactor j^12*sv≤R := by
      simpa only [sv,reserve_succ,Nat.mul_assoc] using h
    have hfit : c*e*sv≤R := by
      unfold e
      rw [hm]
      exact Nat.findGreatest_spec (P := fun k => c*exchange j k*sv≤R) (Nat.zero_le 12)
        (by simpa only [exchange_zero] using hbase)
    have he : 0<e := by unfold e exchange baseFactor raisedFactor; positivity
    obtain ⟨l,hl,f,F⟩ := ih (j+1) (c*e) (Nat.mul_pos hc he) (by omega) hfit (m::d) (!a) r
    have rframe : (()::J)=List.replicate (j+1) () := by rw [List.replicate_succ]
    rw [rframe] at addJ
    have p := ticks_join (ticks_join (ticks_join (ticks_join first G) addD) addJ) F
    have hi' : i≤B := hi.trans (bound j n (by omega) m)
    refine ⟨1+i+1+1+l,?_,f,?_⟩
    · unfold price at hl ⊢
      rw [Nat.succ_mul n (B+3)]
      omega
    · have md : m=⟨pick R c j sv,Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩ := Fin.ext hm
      simpa only [J,N,C,sv,e,O,R',w,show j+1+n=j+(n+1) by omega,hm,md,
        RecipeGreedyTraceMachine.trace,pass,List.reverse_cons,List.append_assoc,
        List.singleton_append,List.replicate_succ] using p

end Patience.Orders.Query.RecipeGreedyTraceTM2
