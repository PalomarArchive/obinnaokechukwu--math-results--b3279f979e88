module
public import Patience.OrdersFixedFactorMachine
public import Patience.OrdersDecodedPaleyQueryCorrect

/-! # Physical dispatch for one already addressed tensor factor
The finite tag selects the actual order-2/36 ROM or the checked Paley
decoder-plus-field machine. Input stacks are passed by bank names,
not copied or built by an uncharged operation. -/
@[expose] public section
namespace Patience.Orders.Query.FactorDispatchMachine

open Binary

inductive Tag | fixed (tag : FixedFactorMachine.Tag) | paley
deriving DecidableEq, Repr

instance : Finite Tag := Finite.of_injective
  (fun t => match t with | .fixed f => Option.some f | .paley => none)
  (by intro a b h; cases a <;> cases b <;> simp_all)

def tag : Factor → Tag
  | .two => .fixed .two
  | .thirtySix => .fixed .thirtySix
  | .paley _ => .paley

def degree : Factor → List Unit
  | .two | .thirtySix => []
  | .paley j => List.replicate (2*j+1) ()

inductive Config where
  | pending (tag : Tag) (degree : List Unit) (left right : List Bool)
  | fixed (unusedDegree : List Unit) (body : FixedFactorMachine.Config)
  | paley (body : DecodedPaleyQueryMachine.Config)
deriving DecidableEq, Repr

abbrev Control := Tag ⊕ (FixedFactorMachine.Control ⊕ DecodedPaleyQueryMachine.Control)

def control : Config → Control
  | .pending f _ _ _ => .inl f
  | .fixed _ c => .inr (.inl (FixedFactorMachine.control c))
  | .paley c => .inr (.inr (DecodedPaleyQueryMachine.control c))

def done : Config → Bool
  | .pending .. => false
  | .fixed _ c => decide (c.pc=.done)
  | .paley c => decide (c.phase=.done)

def output : Config → List Bool
  | .pending .. => []
  | .fixed _ c => c.out
  | .paley c => c.out

def step : Config → Config
  | .pending (.fixed f) d xs ys => .fixed d (FixedFactorMachine.start f xs ys)
  | .pending .paley d xs ys => .paley (DecodedPaleyQueryMachine.start d xs ys)
  | .fixed d c => .fixed d (FixedFactorMachine.step c)
  | .paley c => .paley (DecodedPaleyQueryMachine.step c)

def run : ℕ → Config → Config
  | 0,c => c
  | n+1,c => run n (step c)

theorem run_add (m n : ℕ) (c : Config) : run (m+n) c=run n (run m c) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih (step c)

theorem run_fixed (n : ℕ) (d : List Unit) (c : FixedFactorMachine.Config) :
    run n (.fixed d c)=.fixed d (FixedFactorMachine.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

theorem run_paley (n : ℕ) (c : DecodedPaleyQueryMachine.Config) :
    run n (.paley c)=.paley (DecodedPaleyQueryMachine.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

def start (f : Factor) (xs ys : List Bool) : Config := .pending (tag f) (degree f) xs ys

def factorPrice (w : ℕ) : Factor → ℕ
  | .two | .thirtySix => 1+(2*w+3)
  | .paley j => 1+DecodedPaleyQueryMachine.queryPrice w (2*j+1)

def answered (c : Config) (b : Bool) : Prop := done c=true ∧ output c=[b]

/-- Exact existing physical source factor branch from the two validated
local addresses and already encoded factor information. -/
theorem indexedFactor_input {w : ℕ} (hw : 3<2^w) (f : Factor) (hF : size f<2^w)
    (i j : Fin (size f)) :
    ∃ n≤factorPrice w f,
      let c := run n (start f (bits w i.val) (bits w j.val))
      done c=true ∧ output c=[(indexedFactor w f i j).1] := by
  have hi := i.isLt.trans hF
  have hj := j.isLt.trans hF
  cases f with
  | two =>
    refine ⟨1+(2*w+3),le_rfl,?_⟩
    change answered (run (1+(2*w+3)) (start .two (bits w i.val) (bits w j.val))) _
    rw [run_add 1 (2*w+3)]
    change answered (run (2*w+3) (.fixed [] (FixedFactorMachine.start .two (bits w i.val) (bits w j.val)))) _
    rw [run_fixed,FixedFactorMachine.fixed_input .two w i j hi hj]
    exact ⟨rfl,rfl⟩
  | thirtySix =>
    refine ⟨1+(2*w+3),le_rfl,?_⟩
    change answered (run (1+(2*w+3)) (start .thirtySix (bits w i.val) (bits w j.val))) _
    rw [run_add 1 (2*w+3)]
    change answered (run (2*w+3) (.fixed [] (FixedFactorMachine.start .thirtySix (bits w i.val) (bits w j.val)))) _
    rw [run_fixed,FixedFactorMachine.fixed_input .thirtySix w i j hi hj]
    exact ⟨rfl,rfl⟩
  | paley k =>
    have hQ : 3^(2*k+1)≤2^w := by
      change 3^(2*k+1)+1<2^w at hF
      omega
    obtain ⟨n,hn,hm,hb⟩ := DecodedPaleyQueryMachine.fullPaley_input hw k i j hi hj hQ
    refine ⟨1+n,by simpa only [factorPrice] using Nat.add_le_add_left hn 1,?_⟩
    change answered (run (1+n) (start (.paley k) (bits w i.val) (bits w j.val))) _
    rw [run_add 1 n]
    change answered (run n (.paley (DecodedPaleyQueryMachine.start (List.replicate (2*k+1) ())
      (bits w i.val) (bits w j.val)))) _
    rw [run_paley]
    exact ⟨by simp [done,hm],hb⟩

/-- Boolean equivalence for the older binaryTensor head operation on
valid local digits. This is not an assertion about its gate subtotal. -/
theorem factorAt_input {w : ℕ} (hw : 3<2^w) (f : Factor) (hF : size f<2^w)
    (i j : Fin (size f)) :
    ∃ n≤factorPrice w f,
      let c := run n (start f (bits w i.val) (bits w j.val))
      done c=true ∧ output c=[(factorAt f i.val j.val).1] := by
  obtain ⟨n,hn,hd,hb⟩ := indexedFactor_input hw f hF i j
  obtain ⟨he,_⟩ := indexedFactor_spec w (size f) hw f hF
    (fun k h => by rw [h]; change 3^(2*k+1)≤3^(2*k+1)+1; omega) i j
  refine ⟨n,hn,hd,?_⟩
  simp only [factorAt,i.isLt,j.isLt,dite_true,countedFactor_correct]
  simpa only [he] using hb

end Patience.Orders.Query.FactorDispatchMachine
