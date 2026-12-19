module

public import AdderBounds.Disjoint

@[expose] public section

/-! # From finite counts to the displayed G and J formulas of Lemma 12
Scaling x log₂ x retains the correct endpoints even at zero.
-/
noncomputable section
open Real Finset
namespace AdderBounds.Graph.Config
def g (s : ℝ) := s * logb 2 s
def T (d x p : ℝ) :=
  -g (1-x) + x*logb 2 (d*p) + x*(g (d-1)-g (d-2)) + (g (d-2*x)-g d)/2
def G (d x p q : ℝ) := 2/d*(T d x p + logb 2 q)
def J (d x p q : ℝ) :=
  let y := 2*x/d
  2*G d x p q + 2*g (1-y) - g (1-2*y)
variable {d L K : ℕ} {p : ℝ}

private theorem g_mul (a b : ℝ) : g (a*b)=a*g b+b*g a := by
  by_cases ha : a=0
  · simp [ha,g]
  by_cases hb : b=0
  · simp [hb,g]
  unfold g
  rw [logb_mul ha hb]
  ring

private theorem H_scale {n k : ℕ} (h : k≤n) (a b c : ℝ)
    (hn : (n:ℝ)=c*a) (hk : (k:ℝ)=c*b) :
    H n k = c*(g a - g b - g (a-b)) := by
  change g n - g k - g ((n-k:ℕ):ℝ) = _
  rw [Nat.cast_sub h,hn,hk,← mul_sub,g_mul,g_mul,g_mul]
  ring

private theorem scale_data (hd : 2≤d) (hK : 2≤K) (hL : K≤L) :
    let x := (K:ℝ)/L
    H L K = L*(-g x - g (1-x)) ∧
    H ((d-1)*K) K = K*(g (d-1)-g (d-2)) ∧
    H (L*d) (2*K) = L*(g d-(2*g x+2*x)-g (d-2*x)) := by
  intro x
  have hl : (0:ℝ)<L := Nat.cast_pos.mpr (by omega)
  have hx : (K:ℝ)=L*x := by unfold x; field_simp
  have h₁ : g 1=0 := by simp [g]
  have h₂ : g 2=2 := by
    rw [g,logb,div_self (log_pos (by norm_num : (1:ℝ)<2)).ne',mul_one]
  obtain ⟨hm,hk,_⟩ := parameters hd hL
  refine ⟨?_,?_,?_⟩
  · rw [H_scale hL 1 x L (by ring) hx,h₁,zero_sub]
  · rw [H_scale hk (d-1) 1 K (by rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one];ring)
      (by ring),h₁,sub_zero,show (d:ℝ)-1-1=d-2 by ring]
  · rw [H_scale hm d (2*x) L (by rw [Nat.cast_mul]) (by
        rw [Nat.cast_mul,Nat.cast_ofNat,hx];ring),g_mul 2 x,h₂,mul_comm x 2]

theorem normalize_single (hd : 2≤d) (hK : 2≤K) (hL : K≤L) (hp : 0<p) (q : ℝ) :
    single L d K p q = ((L*d:ℕ):ℝ) * G d (K/(L:ℝ)) p q - 6*bit (L*d+1) := by
  obtain ⟨a,b,c⟩ := scale_data hd hK hL
  have hl : (0:ℝ)<L := Nat.cast_pos.mpr (by omega)
  have he : (0:ℝ)<d := Nat.cast_pos.mpr (by omega)
  rw [single,a,b,c,G,T,logb_mul he.ne' hp.ne',Nat.cast_mul,bit]
  field_simp
  ring

private theorem overlap_id {M r : ℕ} (hm : 2*r≤M) (hM : 0<M) :
    let y := (r:ℝ)/M
    overlap M r = M*(2*g (1-y)-g (1-2*y))-bit (M+1) := by
  intro y
  have hp : (0:ℝ)<M := Nat.cast_pos.mpr hM
  have hy : (r:ℝ)=M*y := by unfold y; field_simp
  rw [overlap,H_scale (by omega : r≤M-r) (1-y) y M (by
    rw [Nat.cast_sub (by omega),hy];ring) hy,H_scale (by omega : r≤M) 1 y M (by ring) hy,
      show (1-y)-y = 1-2*y by ring,show g 1=0 by simp [g]]
  ring

theorem normalize_pair (hd : 2≤d) (hK : 2≤K) (hL : K≤L) (hp : 0<p)
    (hm : 4*K≤L*d) (q : ℝ) :
    2*single L d K p q + overlap (L*d) (2*K) =
      ((L*d:ℕ):ℝ) * J d (K/(L:ℝ)) p q - 13*bit (L*d+1) := by
  have he : ((2*K:ℕ):ℝ)/(L*d:ℕ) = 2*(K/(L:ℝ))/d := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,mul_div_assoc',div_div]
  rw [normalize_single hd hK hL hp,overlap_id (by omega : 2*(2*K)≤L*d) (by omega),he,J]
  ring

end AdderBounds.Graph.Config
