module
public import Patience.ButsonMinorMomentDavenportShell
public import Patience.ButsonMinorMomentFouvryWave

/-! Actual rational phase reduction and the literal Davenport
application to one Fouvry–Tenenbaum friable shell. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The reduced denominator for the numerator p·a has the exact
gcd factor removed, including both cases p∣q and p∤q. -/
def fouvryReducedDenominator (p q : ℕ) : ℕ := q/(p.gcd q)

/-- The actual numerator after reducing a·p against q. -/
def fouvryReducedNumerator (a p q : ℕ) : ℕ := a*(p/(p.gcd q))

theorem fouvryReducedDenominator_pos {p q : ℕ} (hq : 0<q) :
    0<fouvryReducedDenominator p q :=
  Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right p q))
    (Nat.gcd_pos_of_pos_right p hq)

private theorem fouvryReducedNumerator_coprime {a p q : ℕ} (hq : 0<q) (ha : a.Coprime q) :
    (fouvryReducedNumerator a p q).Coprime (fouvryReducedDenominator p q) := by
  unfold fouvryReducedNumerator fouvryReducedDenominator
  exact Nat.coprime_mul_iff_left.mpr
    ⟨ha.of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right p q)),
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right p hq)⟩

/-- Reduction of the literal real phase, with no discarded unit
phase or coprimality loss. -/
theorem fouvryReducedPhase_eq {q p a : ℕ} (hq : 0<q) :
    (a:ℝ)*p/q = (fouvryReducedNumerator a p q:ℕ)/(fouvryReducedDenominator p q:ℝ) := by
  let d := p.gcd q
  have hd : (0:ℝ)<d := by exact_mod_cast Nat.gcd_pos_of_pos_right p hq
  have hp : ((p/d:ℕ):ℝ)*d=p := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left p q)
  have hq' : ((q/d:ℕ):ℝ)*d=q := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right p q)
  have hqn : (0:ℝ)<(q/d:ℕ) := by exact_mod_cast fouvryReducedDenominator_pos (p:=p) hq
  unfold fouvryReducedNumerator fouvryReducedDenominator
  push_cast
  change (a:ℝ)*p/q = (a:ℝ)*((p/d:ℕ):ℝ)/((q/d:ℕ):ℝ)
  rw [←hp,←hq']
  field_simp

/-- The second factor is a genuine smooth positive integer with no
prime less than the crossing prime. -/
def fouvryShellCoeff (X p : ℕ) (y : ℝ) (h : ℕ) : ℂ := by
  classical
  exact if h∈friables X y ∧ (∀ r : ℕ, r.Prime → r∣h → p≤r) then 1 else 0

/-- The exact variable tail cutoff of a source row, with rows outside
the ascending first-crossing constraints switched off. -/
def fouvryShellLength (X p : ℕ) (y T : ℝ) (m : ℕ) : ℕ := by
  classical
  exact if m∈friables X y ∧ (m:ℝ)≤T ∧ T<((m*p:ℕ):ℝ) ∧ m.maxPrimeFac≤p
    then X/(m*p)+1 else 0

/-- Actual absolute rational row wave on the given shifted shell. -/
def fouvryRationalShell (X p B M a q : ℕ) (y T : ℝ) : ℝ :=
  ∑ m∈range M, ‖∑ h∈range (fouvryShellLength X p y T (m+B)),
    fouvryShellCoeff X p y h *
      smoothCircleChar (((((m+B)*p*h:ℕ):ℝ)*(a:ℝ))/(q:ℝ))‖

private theorem fouvryRationalShell_eq {X p B M a q : ℕ} (hq : 0<q)
    (ha : a.Coprime q) (y T : ℝ) :
    let D := fouvryReducedDenominator p q
    let c := fouvryReducedNumerator a p q
    letI : NeZero D := ⟨(fouvryReducedDenominator_pos hq).ne'⟩
    let u := ZMod.unitOfCoprime c (fouvryReducedNumerator_coprime (p:=p) hq ha)
    fouvryRationalShell X p B M a q y T =
      ∑ m∈range M, ‖davenportBlockWave u (fouvryShellLength X p y T (m+B))
        (fouvryShellCoeff X p y) (m+B)‖ := by
  let : NeZero (fouvryReducedDenominator p q) := ⟨(fouvryReducedDenominator_pos hq).ne'⟩
  dsimp only [fouvryRationalShell,davenportBlockWave]
  refine sum_congr rfl (fun m _ => congrArg norm (sum_congr rfl (fun h _ => ?_)))
  congr 1
  rw [smoothCircleChar]
  have hunit : (ZMod.unitOfCoprime (fouvryReducedNumerator a p q)
        (fouvryReducedNumerator_coprime (p:=p) hq ha)).val =
        ((fouvryReducedNumerator a p q : ℕ):ZMod (fouvryReducedDenominator p q)) := rfl
  rw [hunit]
  have hcast :
      (((m+B:ℕ):ZMod (fouvryReducedDenominator p q)) *
        (fouvryReducedNumerator a p q:ℕ) * (h:ℕ)) =
      (((((m+B)*fouvryReducedNumerator a p q*h:ℕ):ℤ)):ZMod (fouvryReducedDenominator p q)) := by
    push_cast
    rfl
  rw [hcast,ZMod.stdAddChar_coe]
  push_cast
  have he := congrArg (fun x : ℝ => (x:ℂ)) (fouvryReducedPhase_eq (p:=p) (a:=a) hq)
  push_cast at he
  congr 1
  calc
    _ = (2*π*Complex.I)*(m+B)*h*((a:ℂ)*p/q) := by ring
    _ = _ := by rw [he]; ring

/-- Davenport's rational bilinear estimate on the actual shifted
friable first-crossing shell, including the two reduced denominator
cases, actual mask and varying row cutoff. -/
theorem fouvryRationalShell_le {X p B M a q : ℕ} (hp : 0<p) (hB : 0<B)
    (hM : 0<M) (hq : 0<q) (ha : a.Coprime q) (y T : ℝ) :
    let H := X/(B*p)+1
    let D := fouvryReducedDenominator p q
    fouvryRationalShell X p B M a q y T ≤
      (1+2*∑ j∈Ico 1 H, 1/(j:ℝ))*((M:ℝ)*H)*
        Real.sqrt (1/(D:ℝ)+1/(M:ℝ)+1/(H:ℝ)+D/((M:ℝ)*H)) := by
  let H := X/(B*p)+1
  let D := fouvryReducedDenominator p q
  let c := fouvryReducedNumerator a p q
  let : NeZero D := ⟨(fouvryReducedDenominator_pos (p:=p) hq).ne'⟩
  let u := ZMod.unitOfCoprime c (fouvryReducedNumerator_coprime (p:=p) hq ha)
  have hA (m : ℕ) (_ : m∈range M) : fouvryShellLength X p y T (m+B)≤H := by
    unfold fouvryShellLength
    split
    · apply Nat.succ_le_succ
      exact Nat.div_le_div_left (Nat.mul_le_mul_right p (Nat.le_add_left B m)) (Nat.mul_pos hB hp)
    · exact Nat.zero_le _
  have hb (h : ℕ) (_ : h∈range H) : ‖fouvryShellCoeff X p y h‖≤1 := by
    unfold fouvryShellCoeff
    split <;> simp
  have hh := davenportShiftedShell_le u hM (show 0<H from Nat.succ_pos _) B
    (fun m => fouvryShellLength X p y T (m+B)) hA (fouvryShellCoeff X p y) hb
  rw [fouvryRationalShell_eq hq ha y T]
  exact hh

end
end Patience.Sharp
