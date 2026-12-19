module

public import UniqueSums.ReservationLoad
public import UniqueSums.Switches
public import UniqueSums.PrefixAllocation
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-! # Giving every paid request its switch and compatible prefix
The extra positions between the switch and the top block cost at most G+1 times the original
Kraft load. Only mutually disjoint reservations can match any one input word. -/
namespace UniqueSums
open scoped BigOperators Classical

abbrev reqTop {m : ℕ→ℕ→ℕ} (a : Request m) := rh a-rk a
abbrev reqLabelLen {m : ℕ→ℕ→ℕ} (s : ℕ→ℕ) (a : Request m) := s (rh a)-rk a-1

/-- Enlarging top blocks [t(a),n(a)) left to p(a) costs at most the number of
possible sites in [h,h+G]; every enlarged request through h covers one original site there. -/
theorem extended_load {ι : Type*} (t n p : ι→ℕ) (wt : ι→ℝ) (hwt : ∀ a,0≤wt a)
    {B : ℝ} (top : ∀ h (T : Finset ι), (∀ a ∈ T,t a≤h ∧ h<n a) → ∑ a ∈ T,wt a≤B)
    (G : ℕ) (hvalid : ∀ a,t a<n a ∧ t a≤p a+G) :
    ∀ h (T : Finset ι), (∀ a ∈ T, p a≤h ∧ h<n a) → ∑ a ∈ T,wt a ≤ (G+1:ℕ)*B := by
  classical
  intro h T hT
  let W:=Finset.Icc h (h+G)
  let z a l := if t a≤l ∧ l<n a then wt a else 0
  have hs (a) (ha : a∈T) : wt a ≤ ∑ l ∈ W,z a l := by
    let l:=max h (t a)
    have hh := hT a ha; have hv := hvalid a
    have hmem : l∈W := Finset.mem_Icc.mpr ⟨le_max_left .., max_le (by omega) (by omega)⟩
    have hchoice : z a l = wt a := ite_eq_left ⟨le_max_right ..,max_lt hh.2 hv.1⟩
    rw [←hchoice]
    exact Finset.single_le_sum (fun b _ => by dsimp [z]; split <;> simp_all) hmem
  have hrow (l : ℕ) : ∑ a ∈ T,z a l ≤ B := by
    dsimp [z]; rw [←Finset.sum_filter]
    exact top _ _ (fun a ha => (Finset.mem_filter.mp ha).2)
  calc ∑ a ∈ T,wt a ≤ _ := Finset.sum_le_sum hs
       _ = ∑ l ∈ W,∑ a ∈ T,z a l := Finset.sum_comm
       _ ≤ ∑ _ ∈ W,B := Finset.sum_le_sum (fun l _ => hrow l)
       _ = _ := by
         rw [Finset.sum_const,nsmul_eq_mul]
         have H : W.card=G+1 := by rw [show W=Finset.Icc h (h+G) from rfl,Nat.card_Icc]; omega
         rw [H]

def reqId {m} (a : Request m) := Nat.pair (rh a) (Nat.pair (rk a) a.val.2.2)
private theorem reqId_inj {m} : Function.Injective (@reqId m) := by
  rintro ⟨⟨n,k,z⟩,h⟩ ⟨⟨n',k',z'⟩,h'⟩ he
  have hh := Nat.pairEquiv.injective (show Nat.pairEquiv (n,Nat.pair k z)=
    Nat.pairEquiv (n',Nat.pair k' z') from he)
  have h1 := congrArg Prod.fst hh; have h2 := congrArg Prod.snd hh
  have hh' := Nat.pairEquiv.injective (show Nat.pairEquiv (k,z)=Nat.pairEquiv (k',z') from h2)
  have h3 := congrArg Prod.fst hh'; have h4 := congrArg Prod.snd hh'
  change n=n' at h1; change k=k' at h3; change z=z' at h4; subst_vars; rfl

/-- The actual source intervals obey the two-endpoint condition in increasing label length. -/
theorem request_endpoint {r : ℕ} (o : ℕ→Fin r) (i : Fin r) {m : ℕ→ℕ→ℕ}
    (hroom : ∀ a : Request m, rk a+1≤freeCount o i (rh a)) {a b : Request m}
    (hd : reqLabelLen (freeCount o i) b ≤ reqLabelLen (freeCount o i) a)
    {v : ℕ} (hvb : v ∈ Finset.Ico (switchBit o i (reqTop b)) (rh b))
    (hva : v ∈ Finset.Ico (switchBit o i (reqTop a)) (rh a)) :
    switchBit o i (reqTop a) ∈ Finset.Ico (switchBit o i (reqTop b)) (rh b) ∨
    rh a-1 ∈ Finset.Ico (switchBit o i (reqTop b)) (rh b) := by
  obtain ⟨hbp,hbn⟩ := Finset.mem_Ico.mp hvb
  obtain ⟨hap,han⟩ := Finset.mem_Ico.mp hva
  by_cases h : rh a≤rh b
  · right; exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · left; apply Finset.mem_Ico.mpr
    refine ⟨switch_mono o i ?_ ,by omega⟩
    have h' := complement_mono o i (show rh b≤rh a by omega)
    have hh1 := hroom a; have hh2 := hroom b
    have hs1 := freeCount_le o i (rh a); have hs2 := freeCount_le o i (rh b)
    change _-_ ≤ _-_ at h'
    dsimp only [reqLabelLen] at hd
    change rh b-rk b ≤ rh a-rk a; omega

/-- Fully assigned prefixes for the counted, enlarged reservations. If two prefixes match the
same integer input their entire reservations are disjoint, not merely their top blocks. -/
theorem assign_reservations {r : ℕ} {α : Fin r → ℝ} (o : ℕ→Fin r) (i : Fin r)
    (u : DemandArray r α) {R D c η : ℝ} (G : ℕ)
    (hbal : ∀ n, |(freeCount o i n:ℝ)-α i*n|≤R) (hc : 0≤c)
    (hD : ∀ h N : ℕ, ∑ n ∈ Finset.Ioc h N,u.demand i n (n-h)≤D)
    (hsmall : c*(2:ℝ)^R*D<1) (hη : η<1/2)
    (hprice : (G+1:ℕ)*((2:ℝ)^(1+R)*c*D) ≤ η)
    (hG : ∀ t, 0<freeCount o i t → t≤switchBit o i t+G) :
    let m:=target u c i
    let s:=freeCount o i
    let len:=reqLabelLen (m:=m) s
    ∃ label : (a : Request m) → Fin (2^(len a)),
      ∀ (a b : Request m), a≠b → ∀ v : ℕ, v%2^(len a)=(label a).val →
      v%2^(len b)=(label b).val →
        Disjoint (Finset.Ico (switchBit o i (reqTop a)) (rh a)) (Finset.Ico (switchBit o i (reqTop b)) (rh b)) := by
  classical
  let m:=target u c i
  let s:=freeCount o i
  let len:=reqLabelLen (m:=m) s
  let p:=fun a : Request m => switchBit o i (reqTop a)
  let key := fun a : Request m => toLex (len a,reqId a)
  let rel := fun b a => key b < key a
  have hwf : WellFounded rel := InvImage.wf key (wellFounded_lt (α:=ℕ ×ₗ ℕ))
  have hrm (a : Request m) : rk a+1 ≤ s (rh a) := by
    apply target_room u i hD hc hsmall a.property.1 a.property.2.1 (hbal _)
    have h := a.property.2.2
    change _ < m (rh a) (rk a) - 2*m (rh a) (rk a+1) at h
    change 0 < m (rh a) (rk a); omega
  have ht (a : Request m) : reqTop a < rh a ∧ reqTop a≤p a+G := by
    have hk : 1≤rk a := a.property.1; have hkn : rk a≤rh a := a.property.2.1
    have hh := hrm a
    have hmon := complement_mono o i (show reqTop a ≤ rh a by exact Nat.sub_le ..)
    change reqTop a - s (reqTop a) ≤ rh a - s (rh a) at hmon
    have hsle := freeCount_le o i (rh a)
    refine ⟨by dsimp [reqTop]; omega,hG _ ?_⟩
    change 0 < s (reqTop a)
    by_contra! hh0
    rw [Nat.eq_zero_of_le_zero hh0,Nat.sub_zero] at hmon
    change rh a-rk a ≤ rh a-s (rh a) at hmon
    change s (rh a) ≤ rh a at hsle
    omega
  have hd (b a) (hba : rel b a) : len b≤len a := (Prod.Lex.monotone_fst _ _ hba.le)
  obtain ⟨w,hw⟩ := interval_prefix_allocation rel hwf len p rh hd
    (fun b a hba ⟨v,hvb,hva⟩ => request_endpoint o i hrm (hd b a hba) hvb hva)
    hη (by intro h T hl
           apply (extended_load reqTop rh p (fun a => ((2:ℝ)^(len a))⁻¹)
             (fun _ => by positivity) (top_reservation_load u i s hbal hc hD hsmall)
             G ht h T (fun a ha => Finset.mem_Ico.mp (hl a ha))).trans hprice)
  refine ⟨w,?_⟩
  intro a b hab v hva hvb
  have hk : key a ≠ key b := fun hh => hab (reqId_inj (congrArg (fun z : ℕ ×ₗ ℕ => (ofLex z).2) hh))
  have clash (x y : Request m) (hxy : rel x y) (hx : v%2^(len x)=(w x).val)
      (hy : v%2^(len y)=(w y).val) {z} (hzx : z ∈ Finset.Ico (p x) (rh x))
      (hzy : z ∈ Finset.Ico (p y) (rh y)) : False := by
    apply hw x y hxy ⟨z,hzx,hzy⟩
    rw [←hy,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (hd x y hxy)),hx]
  apply Finset.disjoint_left.mpr
  intro z hza hzb
  rcases lt_or_gt_of_ne hk with h|h
  · exact clash a b h hva hvb hza hzb
  · exact clash b a h hvb hva hzb hza

end UniqueSums
