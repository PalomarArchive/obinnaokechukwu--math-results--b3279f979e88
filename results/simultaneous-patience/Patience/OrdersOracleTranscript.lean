module
public import Patience.OrdersOracleCounted

/-! # Execute only the three prescribed full-payoff sign queries
The computed addresses and sign values are materialized before evaluating
the signed border. Repeated addresses cannot change the result. -/
@[expose] public section
namespace Patience.Orders.Query
open TourOracle TourBorder Tour

def cache : List (Address × Bool) → Oracle
  | [],_,_ => true
  | (a,b)::xs,i,j => if a=(i,j) then b else cache xs i j

def collect (fs : List Factor) : List Address → List (Address × Bool) × ℕ
  | [] => ([],0)
  | a::xs =>
    let y := countedOracle fs a.1 a.2
    let z := collect fs xs
    ((a,y.1)::z.1,y.2+z.2)

theorem collect_agrees (fs : List Factor) (xs : List Address) :
    Agree (cache (collect fs xs).1) (oracle fs) xs := by
  induction xs with
  | nil => intro a h; simp at h
  | cons a xs ih =>
    intro b hb
    by_cases eq : a=b
    · subst b; simp [collect,cache,countedOracle_correct]
    · have hm : b∈xs := (List.mem_cons.mp hb).resolve_left (Ne.symm eq)
      simpa only [collect,cache,Prod.eta,eq,ite_false] using ih b hm

theorem collect_budget (A R : ℕ) (hR : 0<R) (xs : List Address) :
    (collect (recipe A R) xs).2 ≤ xs.length*gateMajorant A R := by
  induction xs with
  | nil => simp [collect]
  | cons a xs ih =>
    have ha := countedOracle_budget A R hR a.1 a.2
    simp only [collect,List.length_cons,Nat.succ_mul]; omega

def meteredPayoff (A R q : ℕ) {k p : ℕ} (x y : TourAction k p) : ℕ × ℕ :=
  let z := collect (recipe A R) (trace x y)
  (entry (cache z.1) q x y,z.2)

theorem meteredPayoff_spec (A R q : ℕ) (hR : 0<R) {k p : ℕ} (x y : TourAction k p) :
    (meteredPayoff A R q x y).1 = payoff A R q x y ∧
    (meteredPayoff A R q x y).2 ≤ 3*gateMajorant A R := by
  constructor
  · exact trace_suffices _ _ q x y (collect_agrees _ _)
  · exact (collect_budget A R hR _).trans (Nat.mul_le_mul_right _ (trace_length x y))

end Patience.Orders.Query
