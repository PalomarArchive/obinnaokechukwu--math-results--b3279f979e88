module
public import Patience.OrdersFullFieldCleanTM2
public import Patience.OrdersFullFieldPolynomial
public import Patience.OrdersOracleLimits

/-! # Polynomial exact cleanup price
The new standard cleanup uses a fixed finite inventory of physical
banks. Charge the literal length bound after each earlier source
transition, including every bank-drain transition. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.FullFieldCleanTM2
open Turing Turing.TM2to1

instance fullFieldControlFinite : Finite FullFieldMachine.Control := by
  let : Finite CountedModulusMachine.Control := inferInstance
  let : Finite SquareOuterMachine.Control := inferInstance
  unfold FullFieldMachine.Control
  infer_instance

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase
instance : Inhabited Phase :=
  ⟨.inl (FullFieldMachine.control (FullFieldMachine.start [] none none))⟩

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

noncomputable def cardinalClock (M : ℕ) : ℕ :=
  1000*(M+1)^5+1+inventory.length*(M+4*(1000*(M+1)^5)+1)

theorem price_cardinal {a M : ℕ} (h : 3^a≤M) : price a≤cardinalClock M := by
  have ha := FullFieldMachine.cardinal_degree_le h
  have hp := FullFieldMachine.field_price_poly h
  unfold price cardinalClock
  gcongr

theorem cardinal_clock_poly (M : ℕ) :
    cardinalClock M≤(4002*inventory.length+1001)*(M+1)^5 := by
  have hM : M+1≤(M+1)^5 := by
    nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3),Nat.zero_le (M^4),Nat.zero_le (M^5)]
  let p := (M+1)^5
  change M+1≤p at hM
  have hp : 1≤p := by omega
  have haux : M+4*(1000*p)+1≤4002*p := by omega
  have hmul := Nat.mul_le_mul_left inventory.length haux
  change 1000*p+1+inventory.length*(M+4*(1000*p)+1)≤_
  calc
    _ ≤ (1001*p)+inventory.length*(4002*p) := by omega
    _ = _ := by dsimp [p]; ring

theorem price_poly {a M : ℕ} (h : 3^a≤M) :
    price a≤(4002*inventory.length+1001)*(M+1)^5 :=
  (price_cardinal h).trans (cardinal_clock_poly M)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem inventory_bound : inventory.length≤135 := by
  have h : Fintype.card Bank=135 := by decide
  unfold inventory
  rw [Finset.length_toList,←h]
  exact Finset.card_le_univ _

theorem price_explicit_poly {a M : ℕ} (h : 3^a≤M) :
    price a≤542000*(M+1)^5 :=
  by
  have hi := Nat.mul_le_mul_left 4002 inventory_bound
  exact (price_poly h).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hi _ |>.trans (by decide)))

end Patience.Orders.FieldSearch.FullFieldCleanTM2

namespace Patience.Orders.Query
open FieldSearch

/-- Exact selected Paley factor cardinal cap, now in an external
binary width, not in the integer value represented by that width. -/
theorem recipe_field_cardinal_width (A R w : ℕ) (hw : 0<w) (hR : R<2^w)
    {j : ℕ} (h : Factor.paley j∈recipe A R) :
    3^(2*j+1)≤27*w^(A+1) := by
  have hl : inputLength R≤w := Nat.log_lt_of_lt_pow' (ne_of_gt hw) hR
  exact (field_size_in_recipe A R h).trans (by gcongr)

theorem recipe_field_source_clock (A R w : ℕ) (hw : 0<w) (hR : R<2^w)
    {j : ℕ} (h : Factor.paley j∈recipe A R) :
    FullFieldMachine.fieldPrice (2*j+1)≤1000*(27*w^(A+1)+1)^5 :=
  FullFieldMachine.field_price_poly (recipe_field_cardinal_width A R w hw hR h)

theorem recipe_field_clean_clock (A R w : ℕ) (hw : 0<w) (hR : R<2^w)
    {j : ℕ} (h : Factor.paley j∈recipe A R) :
    FullFieldCleanTM2.price (2*j+1)≤542000*(27*w^(A+1)+1)^5 :=
  FullFieldCleanTM2.price_explicit_poly (recipe_field_cardinal_width A R w hw hR h)

end Patience.Orders.Query
