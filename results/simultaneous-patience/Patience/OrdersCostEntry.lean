module
public import Patience.OrdersCostPayoff
public import Patience.OrdersCostHadamard

/-! # Bounded execution of the sign transcript on prepared tensor data
The transcript gives safe coordinates by construction. Each is read from
the same prepared suffix list, and the returned bits retain transcript order. -/
@[expose] public section
namespace Patience.Orders.Query
open Binary Tour TourOracle TourBorder

def InOrder (r : ℕ) (xs : List Address) : Prop := ∀ a∈xs, a.1<r ∧ a.2<r

private theorem gridFirst_in_order {k : ℕ} (hk : 2≤k) (x : Fin (k+1) × Fin (k+1)) :
    InOrder (k+1) [(x.1,targetColumn x.2 (firstTarget x.2))] := by
  intro a ha
  simp only [List.mem_singleton] at ha
  subst a
  refine ⟨x.1.isLt,targetColumn_lt ⟨x.2.isLt,?_,?_⟩⟩
  · unfold firstTarget; split <;> omega
  · unfold firstTarget; split <;> omega

private theorem mainReads_in_order {k : ℕ} (x y : Fin (k+1) × Fin (k+1)) :
    InOrder (k+1) (mainReads x y) := by
  unfold mainReads
  by_cases he : x.2=y.2
  · simp [he,InOrder]
  · simp only [he,ite_false]
    cases hn : successorTarget (k+1) y.2 x.2 with
    | none => simp [InOrder]
    | some n =>
      have h : admissibleArrow (k+1) y.2 x.2 := ⟨y.2.isLt,x.2.isLt,fun e => he (Fin.ext e.symm)⟩
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with ha|ha
      · subst a; exact ⟨x.1.isLt,targetColumn_lt (valid_successor h hn)⟩
      · subst a; exact ⟨y.1.isLt,targetColumn_lt h⟩

private theorem row_in_order {k p : ℕ} (hk : 2≤k) (x : TourAction k p) :
    InOrder (k+1) (rowReads x) := by
  rcases x with _|⟨⟨⟩⟩|⟨(((i|j)|d)|⟨⟩)⟩
  all_goals try exact gridFirst_in_order hk i
  all_goals simp [rowReads,firstReads,InOrder]

private theorem body_in_order {k p : ℕ} (hk : 2≤k) (x y : TourAction k p) :
    InOrder (k+1) (bodyReads x y) := by
  rcases x with _|⟨⟨⟩⟩|⟨(((i|j)|d)|⟨⟩)⟩ <;>
    rcases y with _|⟨⟨⟩⟩|⟨(((a|b)|c)|⟨⟩)⟩
  all_goals try exact mainReads_in_order i a
  all_goals try exact gridFirst_in_order hk i
  all_goals simp [bodyReads,coreReads,padReads,firstReads,InOrder]

theorem trace_in_order {k p : ℕ} (hk : 2≤k) (x y : TourAction k p) :
    InOrder (k+1) (trace x y) := by
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · exact row_in_order hk x a ha
  · exact body_in_order hk x y a ha

/-- Query in transcript order, threading the cost and retaining the output
bits. The input validity certificates are proofs and are erased. -/
def readBitsRun (w : ℕ) (fs : List Factor) (rs : List (Factor × ℕ × ℕ))
    (hrs : rs=radices fs) (hf : width fs<2^w) (xs : List Address) (hx : InOrder (width fs) xs) :
    List Bool × ℕ :=
  List.recOn (motive:=fun ys => InOrder (width fs) ys → List Bool × ℕ) xs (fun _ => ([],0))
    (fun a _ rec h =>
      have ha := h a List.mem_cons_self
      let u := radixSign w fs rs hrs hf ⟨a.1,ha.1⟩ ⟨a.2,ha.2⟩
      let z := rec (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (u.1::z.1,u.2+z.2)) hx

theorem readBitsRun_spec (w T : ℕ) (hw : 3<2^w) (fs : List Factor)
    (rs : List (Factor × ℕ × ℕ)) (hrs : rs=radices fs) (hf : width fs<2^w)
    (hmax : ∀ j, Factor.paley j∈fs → 3^(2*j+1)≤T) (xs : List Address)
    (hx : InOrder (width fs) xs) :
    (readBitsRun w fs rs hrs hf xs hx).1=xs.map (answerAt (oracle fs)) ∧
    (readBitsRun w fs rs hrs hf xs hx).2≤xs.length*(2*D w+B w T+5)*fs.length := by
  induction xs with
  | nil => simp [readBitsRun]
  | cons a as ih =>
    have ha := hx a List.mem_cons_self
    let u : Fin (width fs) := ⟨a.1,ha.1⟩
    let v : Fin (width fs) := ⟨a.2,ha.2⟩
    obtain ⟨he,hc⟩ := radixSign_spec w T hw fs rs hrs hf hmax u v
    have he' : (radixSign w fs rs hrs hf u v).1=answerAt (oracle fs) a := he.trans (oracle_on fs u v).symm
    obtain ⟨ht,hb⟩ := ih (fun b hb => hx b (List.mem_cons_of_mem _ hb))
    have htail : InOrder (width fs) as := fun b hb => hx b (List.mem_cons_of_mem _ hb)
    change ((radixSign w fs rs hrs hf u v).1::(readBitsRun w fs rs hrs hf as htail).1)=_ ∧
      (radixSign w fs rs hrs hf u v).2+(readBitsRun w fs rs hrs hf as htail).2≤_
    simp only [he',ht,List.map_cons,true_and,List.length_cons]
    rw [Nat.succ_mul as.length (2*D w+B w T+5),Nat.add_mul]
    have hh : (2*D w+B w T+5)*fs.length=fs.length*(2*D w+B w T+5) := Nat.mul_comm ..
    rw [hh]
    exact (Nat.add_le_add hc hb).trans_eq (Nat.add_comm ..)

end Patience.Orders.Query
