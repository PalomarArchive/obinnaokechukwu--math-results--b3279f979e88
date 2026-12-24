module
public import Patience.ButsonMinorMomentHarperHighHarmonic

/-! Harper's actual near-zero row count after discharging the entire
large-denominator side. The remaining small-denominator wave is
retained literally, not assumed bounded. -/

@[expose] public section
namespace Patience.Sharp
open Finset Filter Real
noncomputable section

/-- The true Harper row count splits into its elementary density
term, the now unconditional high-denominator term, and only the
actual small-denominator exponential harmonics. -/
theorem harperFriableRow_arc_upper_smallOnly_eventual :
    ∀ᶠ X : ℕ in atTop, ∀ M q a J : ℕ,
      (X:ℝ)^((97:ℝ)/100)≤M → 2*M≤X →
      0<q → (q:ℝ)≤(X:ℝ)^((3:ℝ)/5) → a.Coprime q →
      (J:ℝ)≤(X:ℝ)^((1:ℝ)/20) →
      ∀ y η δ : ℝ, 3≤y → y≤(X:ℝ)^((1:ℝ)/100) → 0≤δ →
      |η|≤1/((q:ℝ)*(X:ℝ)^((3:ℝ)/5)) →
      (((momentFriableRow M y).filter (fun m : ℕ =>
        ‖(((m:ℝ)*((a:ℝ)/(q:ℝ)+η)):UnitAddCircle)‖≤δ)).card:ℝ)
        ≤ 24*(2*(δ+1/(6*((J+1:ℕ):ℝ)))*(friables (2*M) y).card +
        2*(((57600*(1+4*π))*(M:ℝ)/(X:ℝ)^((3:ℝ)/20))*(∑ j∈Icc 1 J, 1/(π*(j:ℝ))) +
          ∑ j∈(Icc 1 J).filter (fun j : ℕ => ((q/(j.gcd q):ℕ):ℝ)<(X:ℝ)^((9:ℝ)/20)),
            ‖∑ m∈momentFriableRow M y, smoothCircleChar (((j*m:ℕ):ℝ)*((a:ℝ)/(q:ℝ)+η))‖/(π*(j:ℝ)))) := by
  filter_upwards [harperHighHarmonics_eventual] with X hh
  intro M q a J hm hMX hq hq1 ha hJ y η δ hy0 hy hδ hη
  refine (momentFriableRow_arc_upper M J y ((a:ℝ)/(q:ℝ)+η) hδ).trans ?_
  have h := hh M q a J hm hMX hq hq1 ha hJ y η hy0 hy hη
  let P (j : ℕ) : Prop := (X:ℝ)^((9:ℝ)/20)≤((q/(j.gcd q):ℕ):ℝ)
  let f (j : ℕ) : ℝ :=
    ‖∑ m∈momentFriableRow M y, smoothCircleChar (((j*m:ℕ):ℝ)*((a:ℝ)/(q:ℝ)+η))‖/(π*(j:ℝ))
  have he : (∑ j∈Icc 1 J, f j) =
      (∑ j∈(Icc 1 J).filter P, f j)+(∑ j∈(Icc 1 J).filter (fun j : ℕ =>
        ((q/(j.gcd q):ℕ):ℝ)<(X:ℝ)^((9:ℝ)/20)), f j) := by
    have hp : (Icc 1 J).filter (fun j => ¬P j) =
        (Icc 1 J).filter (fun j : ℕ => ((q/(j.gcd q):ℕ):ℝ)<(X:ℝ)^((9:ℝ)/20)) := by
      ext j
      simp only [mem_filter,P,not_le]
    rw [←hp,Finset.sum_filter_add_sum_filter_not]
  change 24*(_+2*(∑ j∈Icc 1 J, f j)) ≤ _
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (by norm_num))) (by norm_num)

end
end Patience.Sharp
