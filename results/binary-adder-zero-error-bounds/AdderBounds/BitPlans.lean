module

public import AdderBounds.Tangent
public import AdderBounds.Split

@[expose] public section

/-! # Both maxima over genuine binary couplings -/

noncomputable section
open Real Set
namespace AdderBounds.Spin
abbrev Letter := Fin 2
abbrev Pair := Letter × Letter
def spin (P : Law Letter) := P.p 0 - P.p 1
def plus (a b : Letter) := Bin.join (l:=1) (m:=1) a b
def minus (a b : Letter) := plus a (1-b)
def weight (d : ℝ) (s : Fin 3) := if s=1 then L d / log 2 else 0
def top (d σ : ℝ) (P Q : Law Letter) := (opt σ (spin P) (spin Q) + L d / 2) / log 2
def Maximizes (P Q : Law Letter) (f : Letter → Letter → Fin 3) (d r : ℝ) : Prop :=
  IsGreatest (range fun T : Plan P Q => T.reward (fun x => weight d (f x.1 x.2))) r
variable (P Q : Law Letter) {d : ℝ}
lemma mass_total : P.p 0 + P.p 1 = 1 := by simpa only [Fin.sum_univ_two] using P.total

theorem spin_mem : |spin P| ≤ 1 := by
  unfold spin
  have h := mass_total P
  have h₀ := P.nonneg 0
  have h₁ := P.nonneg 1
  rw [abs_le]
  constructor <;> linarith

theorem bits : P.entropy * log 2 = E (spin P) := by
  have h := mass_total P
  have ht : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [E,binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show (1-spin P)/2 = P.p 1 by unfold spin; linarith, show 1-P.p 1 = P.p 0 by linarith]
  simp only [Law.entropy,Law.mean,Fin.sum_univ_two,negMulLog,logb]
  field_simp
  ring

def mass (u v k : ℝ) (x : Pair) : ℝ :=
  if x.1 = 0 then if x.2 = 0 then cell u v k else cell u (-v) (-k)
  else if x.2=0 then cell (-u) v (-k) else cell (-u) (-v) k

def table {k : ℝ} (hk : valid (spin P) (spin Q) k) : Plan P Q where
  law := {
    p := mass (spin P) (spin Q) k
    nonneg := by
      rintro ⟨i,j⟩
      obtain ⟨h₁,h₂,h₃,h₄⟩ := closed_cells hk
      fin_cases i <;> fin_cases j
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄
    total := by
      norm_num [Fintype.sum_prod_type,Fin.sum_univ_two,mass,cell]
      ring }
  row i := by
    have ht := mass_total P
    fin_cases i <;> norm_num [Fin.sum_univ_two,mass,cell,spin] <;> linarith
  col i := by
    have ht := mass_total Q
    fin_cases i <;> norm_num [Fin.sum_univ_two,mass,cell,spin] <;> linarith

theorem plan_cases (T : Plan P Q) :
    ∃ k, valid (spin P) (spin Q) k ∧ T.law.p = mass (spin P) (spin Q) k := by
  let k := 4*T.law.p (0,0) - 1 - spin P - spin Q
  have a := T.row 0
  have b := T.row 1
  have c₀ := T.col 0
  have t := mass_total P
  have t' := mass_total Q
  simp only [Fin.sum_univ_two] at a b c₀
  have he : T.law.p = mass (spin P) (spin Q) k := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [mass,cell,k,spin] <;> linarith
  refine ⟨k,?_,he⟩
  have hn := T.law.nonneg
  rw [he] at hn
  have h₁ := hn (0,0)
  have h₂ := hn (0,1)
  have h₃ := hn (1,0)
  have h₄ := hn (1,1)
  norm_num [mass,cell] at h₁ h₂ h₃ h₄
  rw [valid,abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

variable {P Q} {k : ℝ}
theorem table_entropy (T : Plan P Q) (he : T.law.p = mass (spin P) (spin Q) k) :
    T.law.entropy * log 2 = H (spin P) (spin Q) k := by
  have ht : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  norm_num [Law.entropy,Law.mean,he,H,Fintype.sum_prod_type,Fin.sum_univ_two,mass,negMulLog,logb]
  field_simp
  ring
theorem plus_reward (d : ℝ) (T : Plan P Q) (he : T.law.p = mass (spin P) (spin Q) k) :
    T.reward (fun x => weight d (plus x.1 x.2)) * log 2 =
      energy (-d) (spin P) (spin Q) k + L d / 2 := by
  have ht : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [Plan.reward,add_mul,table_entropy T he,energy,L_neg]
  norm_num [Law.mean,he,Fintype.sum_prod_type,Fin.sum_univ_two,mass,weight,
    show plus 0 0 ≠ 1 by decide, show plus 0 1 = 1 by decide,
    show plus 1 0 = 1 by decide, show plus 1 1 ≠ 1 by decide,cell]
  field_simp
  ring

theorem minus_reward (d : ℝ) (T : Plan P Q) (he : T.law.p = mass (spin P) (spin Q) k) :
    T.reward (fun x => weight d (minus x.1 x.2)) * log 2 =
      energy d (spin P) (spin Q) k + L d / 2 := by
  have ht : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [Plan.reward,add_mul,table_entropy T he,energy]
  norm_num [Law.mean,he,Fintype.sum_prod_type,Fin.sum_univ_two,mass,weight,
    show minus 0 0 = 1 by decide, show minus 0 1 ≠ 1 by decide,
    show minus 1 0 ≠ 1 by decide, show minus 1 1 = 1 by decide,cell]
  field_simp
  ring

variable (P Q)
theorem realizes {σ : ℝ} {f : Letter → Letter → Fin 3} (hσ : |σ| < 1)
    (h : ∀ (T : Plan P Q) {k : ℝ}, T.law.p = mass (spin P) (spin Q) k →
      T.reward (fun x => weight d (f x.1 x.2)) * log 2 =
        energy σ (spin P) (spin Q) k + L d / 2) :
    Maximizes P Q f d (top d σ P Q) := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨hc,hb⟩ := best hσ (spin_mem P) (spin_mem Q)
  constructor
  · refine ⟨table P Q hc,(eq_div_iff ht.ne').mpr ?_⟩
    exact h _ (k:=c σ (spin P) (spin Q)) rfl
  · rintro _ ⟨T,rfl⟩
    obtain ⟨k,hk,he⟩ := plan_cases P Q T
    rw [top,le_div_iff₀ ht,h T he]
    exact add_le_add (hb k hk) le_rfl

theorem plus_max (hd : |d| < 1) : Maximizes P Q plus d (top d (-d) P Q) :=
  realizes P Q (by simpa) fun T _ he => plus_reward d T he

theorem minus_max (hd : |d| < 1) : Maximizes P Q minus d (top d d P Q) :=
  realizes P Q hd fun T _ he => minus_reward d T he

end AdderBounds.Spin
