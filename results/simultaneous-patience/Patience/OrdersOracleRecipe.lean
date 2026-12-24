module
public import Patience.OrdersOracleTensor
public import Patience.OrdersGreedyBudget

/-! # Retain the exact tensor factors from capped integer selection
All levels and digit choices are found with bounded searches. The integer
witness is accompanied by an actual factor recipe, not reconstructed from
an order-existence theorem after selection. -/
@[expose] public section
namespace Patience.Orders.Query
open Factor

def copiesOf (n : ℕ) (f : List Factor) : List Factor := (List.replicate n f).flatten

theorem width_append (xs ys) : width (xs++ys)=width xs*width ys := by
  induction xs with
  | nil => simp [width]
  | cons a xs ih => simp [width,ih,Nat.mul_assoc]

theorem width_repeat (n f) : width (copiesOf n f)=width f^n := by
  induction n with
  | zero => simp [copiesOf,width]
  | succ n ih =>
    change width (List.replicate n f).flatten=width f^n at ih
    simp [copiesOf,List.replicate_succ,width_append,ih,pow_succ']

def baseList (j : ℕ) : List Factor := [two,two,Factor.paley (j+1)]
def raisedList (j : ℕ) : List Factor := [thirtySix,Factor.paley j]

theorem width_base (j) : width (baseList j)=baseFactor j := by simp [baseList,width,size,baseFactor]; omega
theorem width_raised (j) : width (raisedList j)=raisedFactor j := by simp [raisedList,width,size,raisedFactor]

def exchangeList (j m : ℕ) := copiesOf (12-m) (baseList j) ++ copiesOf m (raisedList j)

theorem width_exchange (j m) : width (exchangeList j m)=exchange j m := by
  simp [exchangeList,width_append,width_repeat,width_base,width_raised,exchange]

def record (R : ℕ) : ℕ → ℕ → ℕ → List Factor
  | 0,_,_ => []
  | n+1,j,c =>
    let m := pick R c j (reserve (j+1) n)
    exchangeList j m ++ record R n (j+1) (c*exchange j m)

theorem record_eq (R n j c) : c*width (record R n j c)=pass R n j c := by
  induction n generalizing j c with
  | zero => simp [record,pass,width]
  | succ n ih => simp only [record,pass,width_append,width_exchange,←Nat.mul_assoc,ih]

def recipeAt (R n : ℕ) : List Factor :=
  let p := Nat.log 2 (R/stock n)
  List.replicate p two ++ record R n 0 (2^p)

theorem width_twos (n) : width (List.replicate n two)=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,width,size,ih,pow_succ']

theorem recipe_order (R n) : width (recipeAt R (n+1))=chosen R n := by
  simp only [recipeAt,width_append,width_twos,record_eq,chosen]

/-- For a small cap keep only the longest fitting initial segment. -/
def depth (A R : ℕ) := Nat.findGreatest (fun n => stock n≤R) (lastLevel A R+1)
def recipe (A R : ℕ) := recipeAt R (depth A R)

theorem depth_fits {R : ℕ} (hR : 0<R) (A : ℕ) : stock (depth A R) ≤ R := by
  exact Nat.findGreatest_spec (P:=fun n => stock n≤R) (Nat.zero_le _) (by simpa [stock] using (show 1≤R by omega))

theorem depth_full (A R : ℕ) (hR : fitThreshold A ≤ R) : depth A R=lastLevel A R+1 := by
  exact Nat.findGreatest_eq (stock_fits A R hR)

theorem recipe_fits (A R : ℕ) (hR : 0<R) : width (recipe A R) ≤ R := by
  have hf := depth_fits hR A
  unfold recipe
  cases hd : depth A R with
  | zero =>
    simpa [recipeAt,record,stock,width_twos] using Nat.pow_log_le_self 2 hR.ne'
  | succ n =>
    rw [recipe_order]
    exact (chosen_available (hd ▸ hf)).2.1

theorem recipe_full (A R : ℕ) (hR : fitThreshold A ≤ R) :
    width (recipe A R) ≤ R ∧ (R:ℝ)< (width (recipe A R):ℝ)*ratio (lastLevel A R) := by
  rw [recipe,depth_full A R hR,recipe_order]
  exact (chosen_available (stock_fits A R hR)).2

end Patience.Orders.Query
