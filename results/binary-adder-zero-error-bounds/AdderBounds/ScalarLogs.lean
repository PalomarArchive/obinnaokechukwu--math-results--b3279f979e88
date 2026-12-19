module

public import AdderBounds.BinaryReduction
public import AdderBounds.Series

@[expose] public section

/-! # Natural logarithm intervals at the paper's prescribed rationals
Each floor sum is recomputed by the kernel via the exact 21-term integer expression.
-/
noncomputable section
open Real
namespace AdderBounds.Scalar
open Spin Precise
def field : ℝ := 2409/3209
def xi : ℝ := 281/10000
def b : ℝ := 2809*xi / (400*(1-xi)+2809*xi)
def q : ℝ := (xi+b)/2
def atSpin : ℝ := 1-2*q

theorem log_two : 0.69314718055994529 < log 2 ∧ log 2 < 0.69314718055994531 := by
  have h := series (u:=2) (v:=1) (b:=69314718055994530934) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h
  constructor <;> linarith only [h.1,h.2]

theorem log_ratio : 0.97455963999813083 < log (53/20) ∧ log (53/20) < 0.97455963999813085 := by
  have h := series (u:=53) (v:=40) (b:=28141245943818553122) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h
  have h₂ := series (u:=2) (v:=1) (b:=69314718055994530934) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h₂
  have he : log ((53:ℝ)/40) = log (53/20) - 1 * log 2 := by
    rw [show (53:ℝ)/40 = (53/20) / (2:ℝ)^1 by norm_num [xi,b,q],
        Real.log_div (by norm_num [xi,b,q]) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,he]

theorem log_partition : 1.53686721959926493 < log (93/20) ∧ log (93/20) < 1.53686721959926495 := by
  have h := series (u:=93) (v:=80) (b:=15057285847937432500) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h
  have h₂ := series (u:=2) (v:=1) (b:=69314718055994530934) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h₂
  have he : log ((93:ℝ)/80) = log (93/20) - 2 * log 2 := by
    rw [show (93:ℝ)/80 = (93/20) / (2:ℝ)^2 by norm_num [xi,b,q],
        Real.log_div (by norm_num [xi,b,q]) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,he]

theorem log_xi : -3.57198570264243698 < log xi ∧ log xi < -3.57198570264243696 := by
  have h := series (u:=1124) (v:=625) (b:=58689738071723488546) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h
  have h₂ := series (u:=2) (v:=1) (b:=69314718055994530934) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h₂
  have he : log ((1124:ℝ)/625) = log xi + 6 * log 2 := by
    rw [show (1124:ℝ)/625 = xi * (2:ℝ)^6 by norm_num [xi,b,q],
        Real.log_mul (by norm_num [xi,b,q]) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,he]

theorem log_one_xi : -0.02850236047271214 < log (1-xi) ∧ log (1-xi) < -0.02850236047271212 := by
  have h := series (u:=9719) (v:=5000) (b:=66464482008723317325) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h
  have h₂ := series (u:=2) (v:=1) (b:=69314718055994530934) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h₂
  have he : log ((9719:ℝ)/5000) = log (1-xi) + 1 * log 2 := by
    rw [show (9719:ℝ)/5000 = (1-xi) * (2:ℝ)^1 by norm_num [xi,b,q],
        Real.log_mul (by norm_num [xi,b,q]) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,he]

theorem log_b : -1.77921375948343574 < log b ∧ log b < -1.77921375948343572 := by
  have h := series (u:=6314632) (v:=4676929) (b:=30022778219640019320) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h
  have h₂ := series (u:=2) (v:=1) (b:=69314718055994530934) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h₂
  have he : log ((6314632:ℝ)/4676929) = log b + 3 * log 2 := by
    rw [show (6314632:ℝ)/4676929 = b * (2:ℝ)^3 by norm_num [xi,b,q],
        Real.log_mul (by norm_num [xi,b,q]) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,he]

theorem log_one_b : -0.18484969730997259 < log (1-b) ∧ log (1-b) < -0.18484969730997257 := by
  have h := series (u:=7775200) (v:=4676929) (b:=50829748324997272779) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h
  have h₂ := series (u:=2) (v:=1) (b:=69314718055994530934) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h₂
  have he : log ((7775200:ℝ)/4676929) = log (1-b) + 1 * log 2 := by
    rw [show (7775200:ℝ)/4676929 = (1-b) * (2:ℝ)^1 by norm_num [xi,b,q],
        Real.log_mul (by norm_num [xi,b,q]) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,he]

theorem log_q : -2.31835483660280686 < log q ∧ log q < -2.31835483660280684 := by
  have h := series (u:=9207507049) (v:=5846161250) (b:=45423388563697437968) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h
  have h₂ := series (u:=2) (v:=1) (b:=69314718055994530934) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h₂
  have he : log ((9207507049:ℝ)/5846161250) = log q + 4 * log 2 := by
    rw [show (9207507049:ℝ)/5846161250 = q * (2:ℝ)^4 by norm_num [xi,b,q],
        Real.log_mul (by norm_num [xi,b,q]) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,he]

theorem log_one_q : -0.10362357476350624 < log (1-q) ∧ log (1-q) < -0.10362357476350622 := by
  have h := series (u:=84331072951) (v:=46769290000) (b:=58952360579643907337) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h
  have h₂ := series (u:=2) (v:=1) (b:=69314718055994530934) (by decide) (by decide) (by decide)
    (by decide +kernel)
  norm_num [scale] at h₂
  have he : log ((84331072951:ℝ)/46769290000) = log (1-q) + 1 * log 2 := by
    rw [show (84331072951:ℝ)/46769290000 = (1-q) * (2:ℝ)^1 by norm_num [xi,b,q],
        Real.log_mul (by norm_num [xi,b,q]) (by norm_num), Real.log_pow]
    norm_num
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,he]

end AdderBounds.Scalar
