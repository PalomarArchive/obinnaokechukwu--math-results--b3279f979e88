module

public import AdderBounds.Envelope
public import AdderBounds.BitPlans

@[expose] public section

/-! # Statement in bits, exact correspondence with the two maxima -/

noncomputable section
open Real Set
namespace AdderBounds.Spin
def fieldOf (z : ℝ) := (exp (2*z*log 2)-1)/(exp (2*z*log 2)+1)
def bitH (p : ℝ) := binEntropy p / log 2
def B (z p q : ℝ) := gain (fieldOf z) (1-2*p) (1-2*q) / log 2
def f (z s : ℝ) := envelope (fieldOf z) (s*log 2) / log 2
def score (z : ℝ) (i : Fin 3) := if i=1 then z else 0
def greatest (P Q : Law Letter) (g : Letter → Letter → Fin 3) (z r : ℝ) :=
  IsGreatest (range fun T : Plan P Q => T.reward (fun x => score z (g x.1 x.2))) r

theorem base_pos : 0 < log 2 := log_pos (by norm_num)

theorem field_eq {z : ℝ} (hz : 0 < z) :
    fieldOf z ∈ Ioo (0:ℝ) 1 ∧ L (fieldOf z) = z * log 2 := by
  have hp := base_pos
  have he : 1 < exp (2*z*log 2) := one_lt_exp_iff.mpr (by positivity)
  have hd : fieldOf z ∈ Ioo (0:ℝ) 1 := by
    exact ⟨div_pos (by linarith) (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩
  have q : (1+fieldOf z)/(1-fieldOf z) = exp (2*z*log 2) := by
    rw [div_eq_iff (sub_pos.mpr hd.2).ne']
    unfold fieldOf
    field_simp
    ring
  refine ⟨hd,?_⟩
  rw [L,←log_div (by linarith only [hd.1]) (sub_pos.mpr hd.2).ne',q,log_exp]
  ring

theorem actual {z : ℝ} (hz : 0 < z) (P Q : Law Letter) :
    ∃ r t, greatest P Q plus z r ∧ greatest P Q minus z t ∧
    B z (P.p 1) (Q.p 1) = (r+t)/2 - P.entropy - Q.entropy - z/2 := by
  obtain ⟨hd,hl⟩ := field_eq hz
  have hw : score z = weight (fieldOf z) := by
    funext i
    rw [score,weight,hl,mul_div_cancel_right₀ _ base_pos.ne']
  refine ⟨top (fieldOf z) (-(fieldOf z)) P Q,top (fieldOf z) (fieldOf z) P Q,?_,?_,?_⟩
  · rw [greatest,hw]; exact plus_max P Q (abs_small hd)
  · rw [greatest,hw]; exact minus_max P Q (abs_small hd)
  · have hs (U : Law Letter) : 1-2*U.p 1 = spin U := by
      unfold spin
      linarith only [mass_total U]
    have hb := base_pos.ne'
    rw [B,hs,hs,gain,←bits P,←bits Q,top,top,hl]
    field_simp
    ring

theorem gain_comm (d u v : ℝ) : gain d u v = gain d v u := by
  have hc (r : ℝ) : c r u v = c r v u := by
    have h : D r u v = D r v u := by
      unfold D
      congr 1
      ring
    unfold c
    rw [h]
    ring
  have hh (k : ℝ) : H u v k = H v u k := by
    have he (x y t : ℝ) : cell x y t = cell y x t := by unfold cell;ring
    rw [H,H,he u v,he u (-v),he (-u) v,he (-u) (-v)]
    ring
  simp only [gain,opt,energy,hc,hh]
  ring

theorem mean_mem {p : ℝ} (hp : p ∈ Icc 0 1) : |1-2*p| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [hp.1,hp.2]

theorem at_mean (p : ℝ) : E (1-2*p) = binEntropy p := by
  rw [E,show (1-(1-2*p))/2=p by ring]

theorem total_mem {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    E x + E y ∈ Icc 0 (2*log 2) := by
  have hx' := E_range hx
  have hy' := E_range hy
  exact ⟨add_nonneg hx'.1 hy'.1,by linarith only [hx'.2,hy'.2]⟩

theorem units {s : ℝ} (hs : s ∈ Icc 0 2) : s*log 2 ∈ Icc 0 (2*log 2) :=
  ⟨mul_nonneg hs.1 base_pos.le,mul_le_mul_of_nonneg_right hs.2 base_pos.le⟩
theorem local_envelope {z : ℝ} (hz : 0 < z) :
    ConvexOn ℝ (Icc 0 2) (f z) ∧
    (∀ s ∈ Icc (0:ℝ) 1, f z s = 0) ∧
    (∀ q ∈ Icc (0:ℝ) (1/2), f z (1+bitH q) = B z (1/2) q) ∧
    (∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1, f z (bitH p+bitH q) ≤ B z p q) ∧
    (∀ s ∈ Icc (0:ℝ) 2, ∃ p ∈ Icc (0:ℝ) 1, ∃ q ∈ Icc (0:ℝ) 1,
      bitH p + bitH q = s ∧ B z p q = f z s) := by
  have hd := (field_eq hz).1
  refine ⟨⟨convex_Icc _ _,?_⟩,?_,?_,?_,?_⟩
  · intro x hx y hy a b ha hb hab
    have h := (convex_envelope hd).2 (units hx) (units hy) ha hb hab
    simp only [smul_eq_mul,f] at h ⊢
    rw [add_mul,mul_assoc,mul_assoc,←mul_div_assoc,←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right h base_pos.le
  · intro s hs
    have hm : s*log 2 ∈ Icc 0 (log 2) :=
      ⟨mul_nonneg hs.1 base_pos.le,mul_le_of_le_one_left base_pos.le hs.2⟩
    rw [f,envelope,(low hd hm).csInf_eq,zero_div]
  · intro q hq
    have hu : 1-2*q ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith only [hq.2],by linarith only [hq.1]⟩
    rw [f,bitH,add_mul,one_mul,div_mul_cancel₀ _ base_pos.ne',←at_mean,add_comm (log 2),
      envelope,(high hd hu).csInf_eq,B,show (1:ℝ)-2*(1/2)=0 by norm_num,gain_comm]
  · intro p hp q hq
    have hx := mean_mem hp
    have hy := mean_mem hq
    rw [f,B,bitH,bitH,add_mul,div_mul_cancel₀ _ base_pos.ne',div_mul_cancel₀ _ base_pos.ne',
      ←at_mean p,←at_mean q]
    exact div_le_div_of_nonneg_right
      ((minimum hd (total_mem hx hy)).2 ⟨_,_,hx,hy,rfl,rfl⟩) base_pos.le
  · intro s hs
    obtain ⟨x,y,hx,hy,he,hg⟩ := (minimum hd (units hs)).1
    have phys {x : ℝ} (h : |x| ≤ 1) : (1-x)/2 ∈ Icc (0:ℝ) 1 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp h
      exact ⟨by linarith,by linarith⟩
    refine ⟨_,phys hx,_,phys hy,?_,?_⟩
    · rw [bitH,bitH,←add_div,div_eq_iff base_pos.ne']
      exact he
    · rw [B,show 1-2*((1-x)/2)=x by ring,show 1-2*((1-y)/2)=y by ring,hg]
      rfl
end AdderBounds.Spin
