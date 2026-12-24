module
public import Patience.OrdersRectangleFinalCoreLayout
public import Patience.OrdersRecipeTranscriptFinite
public import Patience.OrdersRectangleSerialCoreRegisterTM2

/-! # Single actual physical rectangle core
Use identical source preparation for both branch outcomes. Large geometry
produces the actual ordered query banks; the transcript reads those banks and
the actual prepared factor tape. Scoring then consumes the finite receipt
flags and the separately owned copies. The true finite output selector names
the actual result word. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleFinalCoreTM2
open Turing Function Patience.TourBorder Patience.TourOracle Patience.Orders.Binary
open StackLinker StackRegisterLinker RectangleFinalCoreLayout
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
open RectangleSerialCoreTM2 (outputWord)
abbrev Receipt := RecipeReceiptFlags.Receipt

inductive Phase
  | head (p : RectangleGeometryTraceTM2.Phase)
  | read (row col : K) (p : RecipeTranscriptTM2.Phase)
  | score (p : RectangleReceiptScoreTM2.Phase)
  | done (o : Outcome)
  | bad
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def scoreStart (a b : K) (o : Receipt) : RectangleReceiptScoreTM2.Phase :=
  let r := RectangleReceiptScoreTM2.response a o
  .score (.score (.route a b r.head r.pair))

noncomputable def machine (A : ℕ) : Phase → Stmt
  | .head (.small b) => .goto (fun _ => .done (.inl b))
  | .head (.done _ row col d) =>
      .load (fun _ => rawReg.put none) (.goto (fun _ => .read row col (.prefix (.copy d .scan))))
  | .head p => relocate headLayout Phase.head (fun _ => .bad)
      (liftStmt rawReg (RectangleGeometryTraceTM2.machine A p))
  | .read a b (.done o) =>
      .load (fun _ => rawReg.put none) (.goto (fun _ => .score (scoreStart a b o)))
  | .read a b p => relocate (readLayout a b) (Phase.read a b) (fun _ => .bad) (RecipeTranscriptTM2.machine p)
  | .score (.done b) => .goto (fun _ => .done (.inr b))
  | .score p => relocate scoreLayout Phase.score (fun _ => .bad) (liftStmt rawReg (RectangleReceiptScoreTM2.machine p))
  | .done _ => .load (fun _ => rawReg.put none) .halt
  | .bad => .halt

def start : Phase := .head (.head (.head (.raw (.raw (.raw (.front (.choose,.left false)))))))
def input (w m n rank q i j : ℕ) : Cfg :=
  ⟨some start,rawReg.put none,expand (RectangleGeometryTraceTM2.input w m n rank q i j none).stk⟩
def mode : Phase → Option Outcome
  | .done a => some a
  | _ => none
def maxCalls (A : ℕ) := max (A+1) 14

theorem stack_calls (A : ℕ) (p : Phase) : stackCalls (machine A p)≤maxCalls A := by
  cases p with
  | head p =>
    cases p <;> first | (simp only [machine,relocate_calls,lift_calls];exact RectangleGeometryTraceTM2.stack_calls A _) |
      exact Nat.zero_le _
  | read a b p =>
    cases p with
    | «prefix» p =>
      change stackCalls (relocate (readLayout a b) (Phase.read a b) (fun _ => .bad)
        (RecipeTranscriptTM2.machine (.prefix p)))≤maxCalls A
      exact (relocate_calls (show Layout RecipeTranscriptTM2.Alphabet Alphabet from readLayout a b)
        (Phase.read a b) (fun _ => .bad) (RecipeTranscriptTM2.machine _)).le.trans
        ((RecipeTranscriptTM2.stack_calls _).trans (by unfold maxCalls;omega))
    | read r o k p =>
      change stackCalls (relocate (readLayout a b) (Phase.read a b) (fun _ => .bad)
        (RecipeTranscriptTM2.machine (.read r o k p)))≤maxCalls A
      exact (relocate_calls (show Layout RecipeTranscriptTM2.Alphabet Alphabet from readLayout a b)
        (Phase.read a b) (fun _ => .bad) (RecipeTranscriptTM2.machine _)).le.trans
        ((RecipeTranscriptTM2.stack_calls _).trans (by unfold maxCalls;omega))
    | _ => exact Nat.zero_le _
  | score p =>
    cases p <;> first | (simp only [machine,relocate_calls,lift_calls];exact (RectangleReceiptScoreTM2.stack_calls _).trans (by unfold maxCalls;omega)) |
      exact Nat.zero_le _
  | _ => exact Nat.zero_le _

theorem halts (A : ℕ) (o : Outcome) (v : Register) (s : Stacks) :
    TM2.step (machine A) ⟨some (.done o),v,s⟩=some ⟨none,rawReg.put none,s⟩ := rfl

theorem raw_project (w m n rank q i j : ℕ) :
    project rawLayout (input w m n rank q i j).stk=(RectangleRawSimpleTM2.rawInput w m n rank q i j none).stk := by
  funext k
  change List.map id _=_
  exact List.map_id _

theorem raw_frame (w m n rank q i j : ℕ) (b : Bank) (h : ∀ k,b≠rawLayout.slot k) :
    (input w m n rank q i j).stk b=[] := by
  rcases b with ((k|k)|k)
  · rcases k with (k|(k|k))
    · cases k with
      | raw k =>
        cases k with
        | raw k => exact False.elim (h k rfl)
        | cap _ => rfl
      | prep _ => rfl
    · cases k with
      | raw b => cases b <;> rfl
      | numbered _ => rfl
    · rfl
  · rfl
  · rfl

private theorem head_code (A : ℕ) (p : RectangleGeometryTraceTM2.Phase) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (liftStmt rawReg (RectangleGeometryTraceTM2.machine A p)) v (project headLayout s)).l.isSome) :
    machine A (.head p)=relocate headLayout Phase.head (fun _ => .bad)
      (liftStmt rawReg (RectangleGeometryTraceTM2.machine A p)) := by
  cases p <;> first | rfl | cases h

theorem lift_head {A w m n rank q i j nSteps : ℕ} {z : Option Bool}
    {p : RectangleGeometryTraceTM2.Phase} {s : RectangleGeometryTraceTM2.Stacks}
    (h : Ticks (TM2.step (RectangleGeometryTraceTM2.machine A)) nSteps
      (RectangleGeometryTraceTM2.input w m n rank q i j none) ⟨some p,z,s⟩) :
    Ticks (TM2.step (machine A)) nSteps (input w m n rank q i j) ⟨some (.head p),rawReg.put z,expand s⟩ := by
  have h := lift_run rawReg (RectangleGeometryTraceTM2.machine A) h
  have R : Related headLayout Phase.head (fun _ => .bad)
      (liftCfg rawReg (RectangleGeometryTraceTM2.input w m n rank q i j none)) (input w m n rank q i j) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change List.map id _=_
    exact List.map_id _
  obtain ⟨t,T,TP,TF⟩ := StackActiveRelocate.active_to_next headLayout Phase.head (fun _ => .bad)
    (liftStmt rawReg ∘ RectangleGeometryTraceTM2.machine A) (machine A) (head_code A) h R
  have e : t=expand s := by
    funext k
    cases k with
    | inl b =>
      have h' := congrFun TP b
      change List.map id (t (.inl b))=s b at h'
      rwa [List.map_id] at h'
    | inr b => exact TF _ (by intro k Eq;cases Eq)
  rwa [e] at T

theorem encoded_small {A w m n rank q i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hi : i<2^w) (hj : j<2^w)
    (hs : (¬ i < min m n) ∨ (¬ j < min m n) ∨ (¬ (23≤min m n-rank+1))) :
    ∃ k≤RectangleGeometryTraceTM2.price A w+1, ∃ v o s,
      Ticks (TM2.step (machine A)) k (input w m n rank q i j) ⟨some (.done o),v,s⟩ ∧
      outputWord outBank outSymbols o s=bits w (rectPayoff A m n rank q i j) := by
  obtain ⟨k,hk,z,b,s,T,E⟩ := RectangleGeometryTraceTM2.encoded_small (A := A) hm hn hk hi hj hs none
  have F := lift_head T
  refine ⟨k+1,Nat.add_le_add_right hk _,rawReg.put z,.inl b,expand s,ticks_join F (ticks_one rfl),?_⟩
  cases b <;> (change List.map id _=_;rwa [List.map_id])

private theorem read_code (A : ℕ) (a b : K) (p : RecipeTranscriptTM2.Phase) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (RecipeTranscriptTM2.machine p) v (project (readLayout a b) s)).l.isSome) :
    machine A (.read a b p)=relocate (readLayout a b) (Phase.read a b) (fun _ => .bad)
      (RecipeTranscriptTM2.machine p) := by
  cases p <;> first | rfl | cases h

private theorem reader_project (a b : K) (d : RecipeTourTraceTM2.Result) (s : RectangleGeometryTraceTM2.Stacks) :
    project (readLayout a b) (expand s)=
      (RecipeTranscriptTM2.initial d (s RectangleGeometryTraceTM2.prepared) (s RectangleGeometryTraceTM2.template)
        (RectangleGeometryTraceTM2.trace_view a b s)).stk := by
  funext k
  rcases k with (k|k)
  · cases k with
    | trace k => rfl
    | template => change List.map id _=_;exact List.map_id _
    | copy k =>
      cases k with
      | original => change List.map id _=_;exact List.map_id _
      | _ => rfl
    | _ => rfl
  · rfl

private theorem readers_frame {a b : K} (i : RectangleGeometryTraceTM2.Bank)
    (h : ∀ k : RecipeTourTraceTM2.Bank, RectangleGeometryTraceTM2.traceSlot a b k≠i)
    (hT : RectangleGeometryTraceTM2.template≠i) (hS : RectangleGeometryTraceTM2.prepared≠i) :
    ∀ k, (.inl i : Bank)≠readSlot a b k := by
  intro k e
  unfold readSlot at e
  cases hk : port k with
  | none => rw [hk] at e;cases e
  | some p =>
    rw [hk] at e
    have eq := Sum.inl_injective e.symm
    cases p with
    | trace p => exact h p eq
    | stream => exact hS eq
    | template => exact hT eq

theorem embedded_reader {A n : ℕ} (a b : K) (d : RecipeTourTraceTM2.Result) (f : Bool)
    (s : RectangleGeometryTraceTM2.Stacks) (v z : Register) (o : Receipt) (rs : RecipeTranscriptTM2.Stacks)
    (T : Ticks (TM2.step RecipeTranscriptTM2.machine) n
      (RecipeTranscriptTM2.initial d (s RectangleGeometryTraceTM2.prepared) (s RectangleGeometryTraceTM2.template)
        (RectangleGeometryTraceTM2.trace_view a b s)) ⟨some (.done o),z,rs⟩) :
    ∃ t, Ticks (TM2.step (machine A)) (1+n+1)
      ⟨some (.head (.done f a b d)),v,expand s⟩ ⟨some (.score (scoreStart a b o)),rawReg.put none,t⟩ ∧
      t (.inl RectangleGeometryTraceTM2.quantum)=s RectangleGeometryTraceTM2.quantum ∧
      (∀ c k, t (.inl (RectangleGeometryTraceTM2.scoreKey c k))=s (RectangleGeometryTraceTM2.scoreKey c k)) ∧
      (∀ k : Score, t (.inr (.inr k))=[]) := by
  let I := RecipeTranscriptTM2.initial d (s RectangleGeometryTraceTM2.prepared) (s RectangleGeometryTraceTM2.template)
        (RectangleGeometryTraceTM2.trace_view a b s)
  have H : Ticks (TM2.step (machine A)) 1 ⟨some (.head (.done f a b d)),v,expand s⟩
      ⟨some (.read a b (.prefix (.copy d .scan))),rawReg.put none,expand s⟩ := ticks_one rfl
  have R : Related (readLayout a b) (Phase.read a b) (fun _ => .bad) I
      (⟨some (.read a b (.prefix (.copy d .scan))),rawReg.put none,expand s⟩ : Cfg) :=
    ⟨rfl,rfl,reader_project a b d s⟩
  obtain ⟨t,E,_,EF⟩ := StackActiveRelocate.active_to_next (readLayout a b) (Phase.read a b) (fun _ => .bad)
    RecipeTranscriptTM2.machine (machine A) (read_code A a b) T R
  have EQ : ∀ k, readSlot a b k≠(.inl RectangleGeometryTraceTM2.quantum : Bank) := by
    intro k h
    exact readers_frame _ (fun p => (RectangleGeometryTraceTM2.trace_owners_disjoint a b p).1)
      (by decide) (by decide) k h.symm
  have Pscore (c : Bool) (k : RecipeActionCopyTM2.Bank) :
      t (.inl (RectangleGeometryTraceTM2.scoreKey c k))=s (RectangleGeometryTraceTM2.scoreKey c k) :=
    EF _ (readers_frame _ (fun p => (RectangleGeometryTraceTM2.trace_owners_disjoint a b p).2.2.2 c k)
      (by intro e;cases e) (by intro e;cases e))
  have Pempty (k : Score) : t (.inr (.inr k))=[] := by
    apply EF
    intro x E
    unfold readLayout at E
    change _ = readSlot a b x at E
    unfold readSlot at E
    cases h : port x <;> rw [h] at E <;> cases E
  exact ⟨t,ticks_join (ticks_join H E) (ticks_one rfl),EF _ (fun k h => EQ k h.symm),Pscore,Pempty⟩

private theorem score_code (A : ℕ) (p : RectangleReceiptScoreTM2.Phase) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (liftStmt rawReg (RectangleReceiptScoreTM2.machine p)) v (project scoreLayout s)).l.isSome) :
    machine A (.score p)=relocate scoreLayout Phase.score (fun _ => .bad)
      (liftStmt rawReg (RectangleReceiptScoreTM2.machine p)) := by
  cases p <;> first | rfl | cases h

theorem embedded_score {A n : ℕ} (a b : K) (o : Receipt) (t : Stacks) (f : Bool)
    (he : ∀ k : Score, t (.inr (.inr k))=[])
    (s : RectangleReceiptScoreTM2.Stacks)
    (T : Ticks (TM2.step RectangleReceiptScoreTM2.machine) n
      (RectangleReceiptScoreTM2.start a b o none (fun k => t (.inl k))) ⟨some (.done f),some f,s⟩) :
    ∃ y, Ticks (TM2.step (machine A)) (n+1) ⟨some (.score (scoreStart a b o)),rawReg.put none,t⟩
      ⟨some (.done (.inr f)),rawReg.put (some f),y⟩ ∧
      outputWord outBank outSymbols (.inr f) y=RectangleReceiptScoreTM2.value f s := by
  have R : Related scoreLayout Phase.score (fun _ => .bad)
      (liftCfg rawReg (RectangleReceiptScoreTM2.start a b o none (fun k => t (.inl k))))
      (⟨some (.score (scoreStart a b o)),rawReg.put none,t⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | inl k => change List.map id _=_;exact List.map_id _
    | inr k =>
      change List.map id (t (.inr (.inr k)))=[]
      rw [List.map_id,he]
  obtain ⟨y,E,EP,_⟩ := StackActiveRelocate.active_to_next scoreLayout Phase.score (fun _ => .bad)
    (liftStmt rawReg ∘ RectangleReceiptScoreTM2.machine) (machine A) (score_code A) (lift_run rawReg _ T) R
  refine ⟨y,ticks_join E (ticks_one rfl),?_⟩
  change project scoreLayout y=s at EP
  calc
    outputWord outBank outSymbols (.inr f) y=RectangleReceiptScoreTM2.value f (project scoreLayout y) := by
      simp only [outputWord,outSymbols,RectangleReceiptScoreTM2.value,project,List.map_map]
      rfl
    _ = RectangleReceiptScoreTM2.value f s := congrArg (RectangleReceiptScoreTM2.value f) EP


def price (A w : ℕ) :=
  RectangleGeometryTraceTM2.price A w+RecipeTranscriptTM2.transcriptClock A (w+8)+RecipeTourTermScoreMachine.price w+10

theorem transcript_input_width_mono (u u' w : ℕ) (fs : List Factor) (h : u≤u') :
    RecipeTranscriptTM2.readPrice u w fs≤RecipeTranscriptTM2.readPrice u' w fs := by
  unfold RecipeTranscriptTM2.readPrice RecipeTranscriptTM2.loopPrice RecipePreparedQueryLoadMachine.price
  omega

set_option maxHeartbeats 650000 in
theorem encoded_large {A w m n rank q i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hRank : rank<2^w) (hp : 0<rank) (hQ : q<2^w) (hi : i<min m n) (hj : j<min m n)
    (hL : 23≤min m n-rank+1) :
    ∃ k≤price A w, ∃ v o s, Ticks (TM2.step (machine A)) k (input w m n rank q i j) ⟨some (.done o),v,s⟩ ∧
      outputWord outBank outSymbols o s=bits w (rectPayoff A m n rank q i j) := by
  let N := min m n
  let R := Query.cap (N-rank+1)
  let W := W (lastLevel A R+1) R
  let r := width (recipe A R)
  let p := RecipeNumberedGeometryMachine.pads N r
  have hT : 23≤N-rank+1 := hL
  have hR : 0<R := RectangleRawPreparedTM2.cap_positive hL
  have hR4 : 4≤R := (le_cap_iff (by omega : 3≤N-rank+1)).2 hT
  have hr4 : 4≤r := recipe_four A R hR4
  have hfit : r*r+r+3≤N := (side_fits A (N-rank+1) (by omega) hR).trans (by omega)
  let x := (actionIndex (r-1) p).symm
    ((⟨i,hi⟩ : Fin N).cast (RecipeNumberedGeometryMachine.exact_size (width_pos (recipe A R)) hfit).symm)
  let y := (actionIndex (r-1) p).symm
    ((⟨j,hj⟩ : Fin N).cast (RecipeNumberedGeometryMachine.exact_size (width_pos (recipe A R)) hfit).symm)
  have hN : N<2^w := (min_le_left ..).trans_lt hm
  have hw : 3<2^w := by omega
  have hr : r<2^w := (show r≤N by omega).trans_lt hN
  have hF : r<2^W := (recipe_fits A R hR).trans_lt (capWidth (lastLevel A R+1) R)
  have hW : 3<2^W := by omega
  have hAdd : r-1+1=r := Nat.sub_add_cancel (by omega)
  have hP : p≤2^w := (Nat.sub_le ..).trans hN.le
  have hRB : R<2^(w+8) := by
    have hRt : R≤N-rank+1 := cap_le_size _
    have hPos : 0<2^w := by positivity
    rw [show 2^(w+8)=2^w*256 by rw [pow_add];rfl]
    omega
  have hB : RecipePreparedReadController.InBounds w (recipe A R) (trace x y) := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := trace_in_order (show 2≤r-1 by omega) x y z hz
    have h₁' := h₁.trans_eq hAdd
    have h₂' := h₂.trans_eq hAdd
    exact ⟨h₁'.trans hr,h₂'.trans hr,h₁',h₂'⟩
  obtain ⟨k,hk,v,f,a,b,d,s,H,HRecords,HA,HB,Hx₁,Hx₂,Hy₁,Hy₂,Hq,Ht,Hp,_⟩ :=
    RectangleGeometryTraceTM2.large_trace (A := A) hm hn hRank hp hi hj hL q none
  have hRec : RecipeTourTraceTM2.output d (RectangleGeometryTraceTM2.trace_view a b s)=
      (trace x y).map (RecipeTourFirstReadMachine.encode w) := HRecords
  obtain ⟨l,hl,o,s',z,T,_,hBits⟩ :=
    RecipeTranscriptTM2.encoded_transcript hW (recipe A R) hF d (List.replicate W false)
      (List.length_replicate ..) (RectangleGeometryTraceTM2.trace_view a b s) (trace x y) hRec hB
  rw [←Ht,←Hp] at T
  obtain ⟨t,G,GQ,GS,GE⟩ := embedded_reader (A := A) a b d f s (rawReg.put v) z o _ T
  have VQ := GQ.trans Hq
  have vx₁ : RectangleGeometryTraceTM2.scoreFirst (fun k => t (.inl k)) false=
      RecipeActionCopyTM2.first (RecipeLabelMachine.encode w (rawAction x)) := (GS false .copyFirst).trans Hx₁
  have vx₂ : RectangleGeometryTraceTM2.scoreSecond (fun k => t (.inl k)) false=
      RecipeActionCopyTM2.second (RecipeLabelMachine.encode w (rawAction x)) := (GS false .copySecond).trans Hx₂
  have vy₁ : RectangleGeometryTraceTM2.scoreFirst (fun k => t (.inl k)) true=
      RecipeActionCopyTM2.first (RecipeLabelMachine.encode w (rawAction y)) := (GS true .copyFirst).trans Hy₁
  have vy₂ : RectangleGeometryTraceTM2.scoreSecond (fun k => t (.inl k)) true=
      RecipeActionCopyTM2.second (RecipeLabelMachine.encode w (rawAction y)) := (GS true .copySecond).trans Hy₂
  obtain ⟨ns,hns,flip,ss,J,JO⟩ := RectangleReceiptScoreTM2.encoded_score hQ (by omega)
    (lt_of_eq_of_lt hAdd hr) hP (oracle (recipe A R)) x y (fun k => t (.inl k))
    VQ vx₁ vx₂ vy₁ vy₂ o hBits none
  rw [←HA,←HB] at J
  obtain ⟨u,U,UO⟩ := embedded_score (A := A) a b o t flip GE ss J
  have hU : l≤RecipeTranscriptTM2.transcriptClock A (w+8) :=
    (hl.trans (transcript_input_width_mono w (w+8) W (recipe A R) (by omega))).trans
      (RecipeTranscriptTM2.selected_read_price (A := A) hR hRB)
  have H0 := lift_head H
  have payoff := RectanglePayoffHeadTM2.large_rectPayoff (A := A) (q := q) hp hi hj hL
  refine ⟨k+(1+l+1)+(ns+1),?_,rawReg.put (some flip),.inr flip,u,ticks_join (ticks_join H0 G) U,
    UO.trans (JO.trans (congrArg (bits w) payoff.symm))⟩
  unfold price
  omega

theorem encoded {A w m n rank q i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hRank : rank<2^w) (hp : 0<rank) (hQ : q<2^w) (hi : i<2^w) (hj : j<2^w) :
    ∃ k≤price A w, ∃ v o s, Ticks (TM2.step (machine A)) k (input w m n rank q i j) ⟨some (.done o),v,s⟩ ∧
      outputWord outBank outSymbols o s=bits w (rectPayoff A m n rank q i j) := by
  by_cases h : i<min m n ∧ j<min m n ∧ 23≤min m n-rank+1
  · exact encoded_large hm hn hRank hp hQ h.1 h.2.1 h.2.2
  · obtain ⟨k,hk,v,o,s,T,TO⟩ := encoded_small (A := A) hm hn hRank hi hj (by tauto)
    exact ⟨k,hk.trans (by unfold price;omega),v,o,s,T,TO⟩

end Patience.Orders.Query.RectangleFinalCoreTM2
