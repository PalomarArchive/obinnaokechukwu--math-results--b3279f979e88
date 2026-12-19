module

public import AdderBounds.Cartesian

@[expose] public section

/-! # Repeat the entire Cartesian product with unchanged rate -/

noncomputable section
namespace AdderBounds
open Graph.Config Finset
theorem repeat_code {n t k : ℕ} (hn : 0 < n) (hk : 0 < k) (A : Books t n) (he : ZeroError A) :
    ∃ M : Books t (k*n), ZeroError M ∧ Fintype.card (Message M) = Fintype.card (Message A)^k ∧
    rate M = rate A := by
  let emit (x : Fin k → Message A) (i : Fin k) := output A (x i)
  have hi : Function.Injective emit := fun _ _ h => funext fun i => he.2 (congrFun h i)
  have hm : Emits t emit :=
    ⟨fun j x i => (x i j).val,fun _ _ _ => rfl,fun v => ⟨fun i j => v j i j,fun _ => rfl⟩⟩
  have hc : Fintype.card (Fin k → Message A) = Fintype.card (Message A)^k := by
    simp
  have hp : 0 < Fintype.card (Fin k → Message A) := hc.symm ▸ pow_pos (message_pos he) _
  have h := hm.books hp hi
  rw [Fintype.card_fin,hc] at h
  obtain ⟨M,hM,hm⟩ := h
  refine ⟨M,hM,hm,?_⟩
  rw [rate_eq_log_card hM,rate_eq_log_card he,hm,Nat.cast_pow,Nat.cast_mul,Real.logb_pow]
  have hn' := Nat.cast_pos (α:=ℝ) |>.mpr hn
  have hk' := Nat.cast_pos (α:=ℝ) |>.mpr hk
  field_simp
end AdderBounds
