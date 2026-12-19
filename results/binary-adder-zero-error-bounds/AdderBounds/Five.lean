module

public import AdderBounds.Cartesian
public import AdderBounds.FairScore
public import AdderBounds.Digits
public import AdderBounds.LogCertificate

@[expose] public section

/-! # Proof of the five-sender strict lower bound -/

noncomputable section
namespace AdderBounds.Graph.Config
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
variable (g : E → Edge V) (z : V → ℤ)
abbrev FiveInput := FlagBook g five.active × (↥(scores g z) × (E → Fin 4)) ×
  (E → Bool) × (E → Bool) × (E → Bit)
def fiveOut (x : FiveInput g z) (e : E) :=
  five.out (x.1.1 e, flags x.1 e, x.2.1.1.val e, x.2.1.2 e, x.2.2.1 e,
    x.2.2.2.1 e, x.2.2.2.2 e)

theorem five_emits : Emits 5 (fiveOut g z) := by
  have he := Emits.one (fun (x : E → Bit) e => e5 (x e))
  have hd := he.cons (fun (x : E → Bool) e => d5 (x e))
  have hc := hd.cons (fun (x : E → Bool) e => c5 (x e))
  have hb := hc.cons (fun (x : ↥(scores g z) × (E → Fin 4)) e => b5 (x.1.val e) (x.2 e))
  exact hb.cons (fun (x : FlagBook g five.active) e => a5 (x.1 e) (flags x e))

theorem fair_decode {A C Y : Type} [DecidableEq A] {T : Switch A Bool C Y}
    (ht : T.Valid) (hs : T.score = bitZ) : Function.Injective (T.repeated g (scores g z)) := by
  apply T.decoded ht
  intro x y _
  rw [hs]
  exact (Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp y.property).2.symm

theorem five_injective : Function.Injective (fiveOut g z) := by
  let pack (x : FiveInput g z) : five.Input g (scores g z) :=
    (x.1,x.2.1.1,fun e => (x.2.1.2 e,x.2.2.1 e,x.2.2.2.1 e,x.2.2.2.2 e))
  intro x y h
  have he : pack x = pack y := fair_decode g z five_valid rfl h
  have hv (e) := congrFun (congrArg (fun r => r.2.2) he) e
  have ha := congrArg Prod.fst he
  have hb := congrArg (fun r => r.2.1) he
  exact Prod.ext ha
    (Prod.ext (Prod.ext hb (funext fun e => congrArg Prod.fst (hv e)))
      (Prod.ext (funext fun e => congrArg (fun r => r.2.1) (hv e))
        (Prod.ext (funext fun e => congrArg (fun r => r.2.2.1) (hv e))
          (funext fun e => congrArg (fun r => r.2.2.2) (hv e)))))

theorem five_estimate {L d K : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K) (hL : K ≤ L) :
    (((L*d:ℕ):ℝ)*bit 192 + single L d K (1/3) (central d)) / (((L*d:ℕ):ℝ)*4) ≤ capacity 5 := by
  obtain ⟨π,z,hpos,hlog⟩ := pair_gain five.active hd hK hL (by rw [five_fraction]; norm_num)
  let count := Fintype.card (FlagBook (regular π) five.active) * (scores (regular π) z).card
  have he : Fintype.card (Ends L d) = L*d := by simp [Ends]
  have hm : 0 < L*d := Nat.mul_pos (by omega) (by omega)
  have hc : Fintype.card (FiveInput (regular π) z) = count * 32^(L*d) := by
    simp only [FiveInput,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,
      Bit,Fintype.card_fin, he, count]
    have eq : (32:ℕ)^(L*d) = 4^(L*d) * (2^(L*d)*(2^(L*d)*2^(L*d))) := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      rfl
    rw [eq]
    ac_rfl
  have hr := (five_emits (regular π) z).lower (by rw [hc]; exact Nat.mul_pos hpos (by positivity))
    (five_injective _ _) (by rw [he]; exact Nat.mul_pos hm (by decide))
  rw [hc,he,bit_mul hpos (by positivity),bit_pow,Nat.cast_ofNat] at hr
  rw [Fintype.card_fin,five_fraction] at hlog
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hr
  rw [show 192 = 3 * 2 * 32 by decide, bit_mul (by decide) (by decide)]
  linarith only [hlog]

lemma central_log (d : ℕ) : Real.logb 2 (central d) = bit (Nat.fast_choose d (d/2)) - d := by
  unfold central binMass bit
  have hp := Nat.choose_pos (Nat.div_le_self d 2)
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, show Real.logb 2 2 = 1 by
    exact div_self (Real.log_pos (by norm_num : 1 < (2:ℝ))).ne'
, mul_one,Nat.choose_eq_fast_choose]
set_option maxHeartbeats 1100000 in
private theorem five_rate :
    1.9057883 < (38000000000*bit 192 + single 1000000000 38 971300000 (1/3) (central 38)) / (38000000000*4) := by
  have h1 := lower_bit (u:=192) (e:=7) (r:=584962500518563)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h2 := lower_bit (u:=1000000000) (e:=29) (r:=897352853675464)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h3 := upper_bit (u:=971300000) (e:=30) (r:=144658279227321)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h4 := upper_bit (u:=28700000) (e:=25) (r:=225452598809415)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h5 := lower_bit (u:=35938100000) (e:=35) (r:=64795086329080)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h6 := upper_bit (u:=34966800000) (e:=36) (r:=974733277497444)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h7 := upper_bit (u:=38000000000) (e:=36) (r:=854719632274130)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h8 := lower_bit (u:=1942600000) (e:=30) (r:=855341720426335)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h9 := lower_bit (u:=36057400000) (e:=35) (r:=69576320596471)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h10 := lower_bit (u:=38) (e:=5) (r:=247927513357718)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have h11 := upper_bit (u:=38000000001) (e:=36) (r:=854719632236167)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  have h12 := lower_bit (u:=35345263800) (e:=35) (r:=40797858377058)
    (by decide +kernel) (by unfold cert; decide +kernel)
  have hp3 := lower_frac (u:=1) (v:=3) (e:=2) (r:=415037499135098)
    (by decide) (by decide +kernel) (by unfold cert; decide +kernel)
  unfold single
  rw [central_log 38, show Nat.fast_choose 38 (38/2) = 35345263800 by decide +kernel]
  norm_num [H,scale] at *
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hp3]

theorem five_lower : 1.9057883 < capacity 5 := by
  apply lt_of_lt_of_le _ (five_estimate (L:=1000000000) (d:=38) (K:=971300000)
    (by decide) (by decide) (by decide))
  exact five_rate
end AdderBounds.Graph.Config
