module
public import Patience.OrdersFieldScanCost

/-! # Gate-counted irreducibility and square tests select the sign
The counters count the explicit Boolean circuits on two-rail coefficients and
the Boolean conjunctions/disjunctions in the finite scans. List/index control
and integer address arithmetic are separate. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.Gates

def productBudget (a : ℕ) := (a+1)*((a+1)*24+12)

def splitRun {a : ℕ} (w : Word a) (d : Fin a) : Bool × ℕ :=
  if d.val=0 then (true,0) else
    scan (· && ·) true (fun u =>
      scan (· && ·) true (fun v => let z := productRun w u v; (!z.1,z.2+1))
        (words (a-d.val))) (words d.val)

def splitBudget (a : ℕ) := (3^a)*(3^a*(productBudget a+2)+1)

theorem splitRun_spec {a : ℕ} (w : Word a) (d : Fin a) :
    (splitRun w d).1=splitTest w d ∧ (splitRun w d).2≤splitBudget a := by
  by_cases hd : d.val=0
  · simp [splitRun,splitTest,hd]
  simp only [splitRun,splitTest,hd,ite_false]
  constructor
  · simp only [scan_all,(productRun_spec _ _ _).1]
  · have hi : 3^(a-d.val)≤3^a := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have ho : 3^d.val≤3^a := Nat.pow_le_pow_right (by decide) d.isLt.le
    let g (u : Word d.val) (v : Word (a-d.val)) : Bool × ℕ :=
      let z := productRun w u v; (!z.1,z.2+1)
    have hinner (u : Word d.val) : (scan (· && ·) true (g u) (words (a-d.val))).2 ≤ 3^a*(productBudget a+2) := by
      apply (scan_bound _ _ _ _ (productBudget a+1) (fun v _ => Nat.add_le_add_right (productRun_spec w u v).2 1)).trans
      simpa [words_length] using Nat.mul_le_mul_right (productBudget a+2) hi
    apply (scan_bound _ _ _ _ _ (fun u _ => hinner u)).trans
    simpa [words_length,splitBudget] using Nat.mul_le_mul_right (3^a*(productBudget a+2)+1) ho

def testRun {a : ℕ} (w : Word a) : Bool × ℕ := scan (· && ·) true (splitRun w) (List.finRange a)

theorem testRun_spec {a : ℕ} (w : Word a) : (testRun w).1=factorTest w ∧ (testRun w).2 ≤ a*(splitBudget a+1) := by
  constructor
  · simp only [testRun,scan_all,(splitRun_spec _ _).1,factorTest]
  · simpa [testRun] using scan_bound (· && ·) true (splitRun w) (List.finRange a) _ (fun d _ => (splitRun_spec w d).2)

def first {α : Type*} (f : α → Bool × ℕ) : List α → Option α × ℕ
  | [] => (none,0)
  | x::xs =>
    let u := f x
    if u.1 then (some x,u.2) else let v := first f xs; (v.1,u.2+v.2)

theorem first_spec {α : Type*} (f : α → Bool × ℕ) (xs : List α) (b : ℕ) (h : ∀ x ∈ xs,(f x).2≤b) :
    (first f xs).1=xs.find? (fun x => (f x).1) ∧ (first f xs).2≤xs.length*b := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    obtain ⟨hv,hw⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hx := h x List.mem_cons_self
    cases he : (f x).1 <;> simp [first,he,hv,Nat.succ_mul] <;> omega

def countedModulus (a : ℕ) := first testRun (words a)
def modulusBudget (a : ℕ) := 3^a*(a*(splitBudget a+1))

theorem countedModulus_spec (a : ℕ) :
    (countedModulus a).1=findModulus a ∧ (countedModulus a).2≤modulusBudget a := by
  have hh := first_spec testRun (words a) _ (fun x _ => (testRun_spec x).2)
  simpa only [countedModulus,modulusBudget,words_length,(testRun_spec _).1,factorTest_eq,findModulus] using hh

def squareBudget (a : ℕ) := 3^a*(3^a*((2*a+1)*((2*a+1)*48+30)+1)+1)
def countedBit (a : ℕ) (x y : Option (Word a)) : Bool × ℕ :=
  let c := countedModulus a
  match c.1,x,y with
  | some m,some u,some v =>
    if u=v then (false,c.2) else
      let b := squareRun m (u-v); (b.1,c.2+b.2)
  | _,_,_ => (true,c.2)

theorem countedBit_spec (a : ℕ) (x y : Option (Word a)) :
    (countedBit a x y).1=computedBit a x y ∧ (countedBit a x y).2≤modulusBudget a+squareBudget a := by
  obtain ⟨hm,hb⟩ := countedModulus_spec a
  cases he : (countedModulus a).1 with
  | none => simp [countedBit,computedBit,he,←hm]; omega
  | some m =>
    cases x with
    | none => cases y <;> simp [countedBit,computedBit,he,←hm,tableBit] <;> omega
    | some u =>
      cases y with
      | none => simp [countedBit,computedBit,he,←hm,tableBit]; omega
      | some v =>
        by_cases huv : u=v
        · simp [countedBit,computedBit,he,←hm,tableBit,huv]; omega
        · simpa only [countedBit,computedBit,he,←hm,tableBit,huv,ite_false,squareBudget]
            using And.intro (squareRun_spec m (u-v)).1 (Nat.add_le_add hb (squareRun_spec m (u-v)).2)

end Patience.Orders.FieldSearch.Gates
