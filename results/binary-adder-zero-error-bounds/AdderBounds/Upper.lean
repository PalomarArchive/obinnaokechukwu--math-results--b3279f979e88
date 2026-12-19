module

public import AdderBounds.Average

@[expose] public section
/-! # The general converse (Theorem 2)
No tuning parameters: all constants are the explicit terms in equation (8).
-/
noncomputable section
open Finset Real
namespace AdderBounds
namespace Bin
open AdderBounds.Rank
variable {n l m : ℕ}

private theorem separate_rate (ht : 2 ≤ l+m) (hn : 0 < n)
    (hl : l = leftSize (l+m)) (hm : m = rightSize (l+m))
    (G : Group l n) (H : Group m n) (hi : Separate G H) :
    (G.total + H.total) / n ≤ upper (l+m) := by
  let a (i : Fin n) := G.stat Law.front i Law.entropy
  let b (i : Fin n) := H.stat Law.back i Law.entropy
  let p (i : Fin n) := G.stat Law.front i tau
  let q (i : Fin n) := H.stat Law.back i tau
  have h₁ (i : Fin n) : Profile (l+m) l (a i) (p i) :=
    profile ht (by have := (sizes ht).1; omega) G Law.front i (fun P f => P.front_mean i f)
  have h₂ (i : Fin n) : Profile (l+m) m (b i) (q i) :=
    profile ht (by obtain ⟨_,_,_⟩ := sizes ht; omega) H Law.back i (fun P f => P.back_mean i f)
  have ha (i : Fin n) : eta (l+m)*(a i + b i - h (rightSize (l+m)) - delta (l+m)) ≤
      cStar (l+m)*p i*q i := by
    have h₁' := h₁ i
    have h₂' := h₂ i
    unfold Profile at h₁' h₂'
    apply affine ht h₁'.1 h₂'.1
    · rw [← hl]; exact h₁'.2.1
    · rw [← hm]; exact h₂'.2.1
    · conv_rhs => rw [← hl]
      exact h₁'.2.2
    · conv_rhs => rw [← hm]
      exact h₂'.2.2
  have hs : (∑ i, (a i + b i - h (l+m) +
      eta (l+m)*(a i + b i - h (rightSize (l+m)) - delta (l+m)))) ≤ 0 :=
    le_trans (sum_le_sum fun i _ => add_le_add (le_refl _) (ha i)) (avg_bound ht hi)
  have he : (∑ i, (a i + b i)) = G.total + H.total := avg_rate hi
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_sub_distrib,he] at hs
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  apply rearrange ht
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← mul_le_mul_iff_right₀ hp,mul_zero]
  field_simp
  linarith only [hs]

end Bin

theorem general_rate {t n : ℕ} (ht : 2 ≤ t) (hn : 0 < n) (A : Books t n) (he : ZeroError A) :
    rate A ≤ upper t := by
  have e := (Bin.sizes ht).2.2
  suffices ∀ B : Books (leftSize t + rightSize t) n, ZeroError B → rate B ≤ upper t by
    rw [e] at this
    exact this A he
  intro B hB
  obtain ⟨G,H,hg,hr⟩ := Bin.split B hB
  rw [hr]
  have h := Bin.separate_rate (by rwa [e]) hn (by rw [e]) (by rw [e]) G H hg
  rw [e] at h
  exact h

theorem all_sender_converse : AllSenderConverse := by
  intro t ht
  exact ⟨upper_transfer (fun hn A he => general_rate ht hn A he), Bin.strict_upper ht⟩

end AdderBounds
