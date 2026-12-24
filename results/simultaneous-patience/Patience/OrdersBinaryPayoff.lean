module
public import Patience.OrdersBinarySign

/-! # Plug the counted binary chooser, field circuits and decoder into a payoff
Each reported gate is part of the deterministic computation. The program
does not time the construction of the initial stock or software control. -/
@[expose] public section
namespace Patience.Orders.Query
open Binary TourOracle TourBorder

def signAt (w : ℕ) (fs : List Factor) (x : Address) : Bool × ℕ :=
  if (x.1<width fs ∧ x.2<width fs) then allSign w fs x.1 x.2 else (true,0)

theorem signAt_spec (A R : ℕ) (hR : 4≤R) (x : Address) :
    (signAt (inputLength R) (recipe A R) x).1=oracle (recipe A R) x.1 x.2 ∧
    (signAt (inputLength R) (recipe A R) x).2≤signBound A R := by
  by_cases hi : x.1<width (recipe A R) <;> by_cases hj : x.2<width (recipe A R)
  · simpa only [signAt,hi,hj,and_self,ite_true] using selected_sign A R hR ⟨x.1,hi⟩ ⟨x.2,hj⟩
  all_goals simp [signAt,oracle,hi,hj]

def queryReads (f : Address→Bool×ℕ) : List Address → List (Address × Bool) × ℕ
  | [] => ([],0)
  | x::xs => let u := f x; let z := queryReads f xs; ((x,u.1)::z.1,u.2+z.2)

theorem queryReads_spec (f : Address→Bool×ℕ) (B : Oracle) (K : ℕ) (xs : List Address)
    (h : ∀ x,(f x).1=B x.1 x.2 ∧ (f x).2≤K) :
    Agree (cache (queryReads f xs).1) B xs ∧ (queryReads f xs).2≤xs.length*K := by
  induction xs with
  | nil => exact ⟨fun _ h => by simp at h,by simp [queryReads]⟩
  | cons a xs ih =>
    constructor
    · intro b hb
      by_cases he : a=b
      · subst b; simp [queryReads,cache,(h a).1]
      · have hm : b∈xs := (List.mem_cons.mp hb).resolve_left (Ne.symm he)
        simpa only [queryReads,cache,Prod.eta,he,ite_false] using ih.1 b hm
    · have ha := (h a).2
      have ht := ih.2
      simp only [queryReads,List.length_cons,Nat.succ_mul]; omega

def binaryPayoff (A R q : ℕ) {k p : ℕ} (x y : TourAction k p) : ℕ × ℕ :=
  let c := binaryRecipe A R
  let z := queryReads (signAt (inputLength R) c.1) (trace x y)
  (entry (cache z.1) q x y,c.2+z.2)

theorem binaryPayoff_spec (A R q : ℕ) (hR : 4≤R) {k p : ℕ} (x y : TourAction k p) :
    (binaryPayoff A R q x y).1=payoff A R q x y ∧
    (binaryPayoff A R q x y).2 ≤ inputLength R^(A+1)*decisionBudget R+3*signBound A R := by
  obtain ⟨he,hc⟩ := binaryRecipe_spec A R (by omega)
  obtain ⟨ha,hb⟩ := queryReads_spec (signAt (inputLength R) (recipe A R))
    (oracle (recipe A R)) (signBound A R) (trace x y) (signAt_spec A R hR)
  dsimp only [binaryPayoff]
  rw [he]
  exact ⟨trace_suffices _ _ _ _ _ ha,Nat.add_le_add hc (hb.trans (Nat.mul_le_mul_right _ (trace_length x y)))⟩

end Patience.Orders.Query
