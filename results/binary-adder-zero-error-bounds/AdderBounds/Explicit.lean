module

public import AdderBounds.Ordered
public import AdderBounds.ShortRate

@[expose] public section

/-! # The prescribed shorter two-sender code on K108
The two literal images are independent books. No graph or tie-break remains unspecified.
-/
noncomputable section
open Finset
namespace AdderBounds.Graph.Clique
variable {m : ℕ}
def explicitBooks {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    (ρ : Fin m ≃ E) (d : E → Edge V) : Books 2 (m*6) :=
  ![univ.image (first ρ d), univ.image (second ρ d)]

private lemma actual {A B : Type} [Fintype A] [Fintype B] {n : ℕ}
    (a : A → Word n (Fin 2)) (b : B → Word n (Fin 2))
    (h : Function.Injective (plus2 a b)) (hp : 0 < Fintype.card A * Fintype.card B) :
    let M : Books 2 n := ![univ.image a,univ.image b]
    ZeroError M ∧ Fintype.card (Message M) = Fintype.card A * Fintype.card B := by
  intro M
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_right hp)
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_left hp)
  have ha : Function.Injective a := fun i j hij =>
    congrArg Prod.fst (h (a₁:=(i,y)) (a₂:=(j,y)) (by funext k; simp [plus2,hij]))
  have hb : Function.Injective b := fun i j hij =>
    congrArg Prod.snd (h (a₁:=(x,i)) (a₂:=(x,j)) (by funext k; simp [plus2,hij]))
  have decode (p : Message M) :
      ∃ i j, (p 0).val=a i ∧ (p 1).val=b j ∧ output M p=plus2 a b (i,j) := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (show (p 0).val ∈ univ.image a from (p 0).property)
    obtain ⟨j,_,hj⟩ := mem_image.mp (show (p 1).val ∈ univ.image b from (p 1).property)
    refine ⟨i,j,hi.symm,hj.symm,?_⟩
    funext k
    rw [output,Fin.sum_univ_two,plus2]
    simp [hi,hj]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    fin_cases i
    · exact ⟨a x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
    · exact ⟨b y,mem_image.mpr ⟨y,mem_univ _,rfl⟩⟩
  · intro p q e
    obtain ⟨i,j,hi,hj,he⟩ := decode p
    obtain ⟨i',j',hi',hj',he'⟩ := decode q
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (h (he.symm.trans (e.trans he')))
    funext k
    fin_cases k
    · exact Subtype.ext (hi.trans hi'.symm)
    · exact Subtype.ext (hj.trans hj'.symm)
  · rw [message_card,Fin.prod_univ_two]
    change (univ.image a).card * (univ.image b).card = _
    rw [card_image_of_injective _ ha,card_image_of_injective _ hb,card_univ,card_univ]

private lemma estimate {a b m : ℕ} {F G : ℝ}
    (hF : 0 < F) (hG : 0 < G)
    (hf : F ≤ (a : ℝ) / 15^m) (hg : G ≤ (b : ℝ) / 16^m) :
    0 < a*b ∧ 240^m * (F*G) ≤ ((a*b : ℕ) : ℝ) := by
  have ha := (le_div_iff₀ (by positivity)).mp hf
  have hb := (le_div_iff₀ (by positivity)).mp hg
  have h : 240^m * (F*G) ≤ ((a*b : ℕ) : ℝ) := by
    rw [Nat.cast_mul, show (240:ℝ)=15*16 by norm_num,mul_pow,mul_comm,mul_mul_mul_comm]
    exact mul_le_mul ha hb (by positivity) (Nat.cast_nonneg _)
  exact ⟨Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h),h⟩

theorem ordered_code {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
    (ρ : Fin m ≃ E) (d : E → Edge V) (k : ℕ) (hr : ∀ v, (incident d univ v).card=k) :
    ZeroError (explicitBooks ρ d) ∧
      240^m * (growth d (1/5) * Q k (7/8) 1 ^ Fintype.card V) ≤
        (Fintype.card (Message (explicitBooks ρ d)):ℝ) := by
  have hcard : Fintype.card E=m := (Fintype.card_congr ρ.symm).trans (Fintype.card_fin _)
  have ha : growth d (1/5) ≤
      (Fintype.card (FlagBook d two.active) : ℝ) / 15 ^ m := by
    simpa only [growth,two_fraction,Fintype.card_fin,Nat.cast_ofNat,hcard] using flag_size d two.active
  have hb := target_size d k hr
  rw [hcard] at hb
  obtain ⟨hp,h⟩ := estimate (growth_pos d (by norm_num : (0:ℝ)≤1/5))
    (pow_pos (Q_pos k 1 (by norm_num) (by norm_num)) _) ha hb
  obtain ⟨hz,hc⟩ := actual _ _ (ordered_inj ρ d) (by simpa only [Fintype.card_coe] using hp)
  refine ⟨hz,?_⟩
  unfold explicitBooks
  rw [hc,Fintype.card_coe]
  exact h

theorem labels108 : Fintype.card (Label (Fin 108)) = 5778 := by
  have h := edges (Fin 108)
  rw [Fintype.card_fin] at h
  omega

def shorter : Books 2 34668 := explicitBooks (order labels108) arrow

theorem prescribed : Sorted (order labels108) ∧ ZeroError shorter ∧
    1.3201740 < rate shorter := by
  obtain ⟨ha,hc⟩ := ordered_code (order labels108) arrow 107 (fun v => by
    rw [regular,Fintype.card_fin])
  rw [Fintype.card_fin] at hc
  exact ⟨(sorted_exists labels108).choose_spec,ha,short_rate ha (Fintype.card_fin 108) hc⟩

end AdderBounds.Graph.Clique
