module
public import Patience.OrdersFullFieldCorrect
public import Patience.OrdersSquareOuterTM2Cost

/-! # Cardinal polynomial clock for the actual exhaustive FullField source
The nested modulus enumeration and square detection prices are the
literal proved physical source transition prices. The field-cardinality
cap bounds 3^a, not merely the bit width of a field element. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.FullFieldMachine

def cardinalModulusClock (M : ℕ) : ℕ :=
  2*M+1+M*(M*(8*M+8+M*((M+1)*(32*M+45)+5*M+5+18*M+17))+5*M+4+5*M+6)

def cardinalFieldClock (M : ℕ) : ℕ :=
  cardinalModulusClock M+SquareOuterTM2.cardinalClock M+19*M+12

theorem cardinal_degree_le {a M : ℕ} (h : 3^a≤M) : a≤M :=
  (Nat.lt_pow_self (by decide : 1<3)).le.trans h

theorem modulus_bound_cardinal {a M : ℕ} (h : 3^a≤M) :
    modulusBound a≤cardinalModulusClock M := by
  have ha := cardinal_degree_le h
  unfold modulusBound cardinalModulusClock CountedModulusMachine.selectPrice
    CountedModulusMachine.testBound ModulusDegreeMachine.degreePrice SplitFactorRowMachine.productPrice
  gcongr

theorem field_price_cardinal {a M : ℕ} (h : 3^a≤M) :
    fieldPrice a≤cardinalFieldClock M := by
  have ha := cardinal_degree_le h
  have hm := modulus_bound_cardinal h
  have hs : squareBound a≤SquareOuterTM2.cardinalClock M :=
    SquareOuterTM2.clock_bound h
  unfold fieldPrice cardinalFieldClock
  omega

theorem cardinal_clock_poly (M : ℕ) : cardinalFieldClock M≤1000*(M+1)^5 := by
  unfold cardinalFieldClock cardinalModulusClock SquareOuterTM2.cardinalClock
  nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3),
    Nat.zero_le (M^4), Nat.zero_le (M^5)]

theorem field_price_poly {a M : ℕ} (h : 3^a≤M) :
    fieldPrice a≤1000*(M+1)^5 :=
  (field_price_cardinal h).trans (cardinal_clock_poly M)

end Patience.Orders.FieldSearch.FullFieldMachine
