module

public import UniqueSums.LowestBit
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic

@[expose] public section

/-! # The explicit set and its double
Equation (3) of the manuscript. Only the lowest unequal binary digit matters;
there is no requirement that all odd digits of the final union vanish. -/

namespace UniqueSums

/-- Numbers with only the digits 0 and 1 in base four. -/
def CantorFour : Set ℕ := {n | ∀ j, Odd j → n.testBit j = false}

/-- Value in the j-th piece of the explicit example. -/
def piece (j u : ℕ) : ℕ := 4^j * (1 + 4*(2*j+1)*u)

/-- Equation labelled `eq:explicit`. -/
def explicitA : Set ℕ := {a | ∃ j u, u ∈ CantorFour ∧ a = piece j u}

theorem cantor_even_valuation {u v : ℕ} (hu : u ∈ CantorFour) (hv : v ∈ CantorFour)
    (hne : u ≠ v) : Even (padicValInt 2 ((u : ℤ) - v)) := by
  apply first_bit_mem_of_causal (A := CantorFour) (S := {k | Even k}) _ hu hv hne
  intro a b k hk _
  have hk' : Odd k := Nat.not_even_iff_odd.mp hk
  exact (a.property k hk').trans (b.property k hk').symm

private theorem val_four_pow (j : ℕ) : padicValInt 2 ((4:ℤ)^j) = 2*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, padicValInt.mul (by positivity) (by decide), ih]
    have h4 : padicValInt 2 (4:ℤ) = 2 := by
      rw [show (4:ℤ) = 2*2 by norm_num, padicValInt.mul (by decide) (by decide)]
      rw [show padicValInt 2 (2:ℤ) = 1 from padicValInt_self (p := 2)]
    omega

private theorem val_odd (z : ℤ) (hz : Odd z) : padicValInt 2 z = 0 := by
  apply padicValInt.eq_zero_of_not_dvd (p := 2)
  obtain ⟨x,hx⟩ := hz
  omega

private theorem piece_sub_lt {j k : ℕ} (hjk : j < k) (u v : ℕ) :
    padicValInt 2 ((piece j u : ℤ) - piece k v) = 2*j := by
  obtain ⟨r,hr⟩ : ∃ r, k = j+(r+1) := ⟨k-j-1, by omega⟩
  let t : ℤ := 1 + 4*(2*(j:ℤ)+1)*u - 4^(r+1)*(1+4*(2*(k:ℤ)+1)*v)
  have he : (piece j u : ℤ) - piece k v = 4^j*t := by
    simp only [piece, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow]
    change _ = 4^j*(1+4*(2*(j:ℤ)+1)*u-4^(r+1)*(1+4*(2*(k:ℤ)+1)*v))
    rw [show (4:ℤ)^k = 4^j*4^(r+1) by rw [← pow_add, ← hr]]
    ring
  have hodd : Odd t := by
    refine ⟨2*((2*(j:ℤ)+1)*u) - 2*4^r*(1+4*(2*(k:ℤ)+1)*v), ?_⟩
    dsimp [t]; rw [pow_succ]; ring
  rw [he, padicValInt.mul (by positivity) (by obtain ⟨x,hx⟩ := hodd; omega),
    val_four_pow, val_odd _ hodd, add_zero]

/-- Every nonzero difference of the explicit A has even binary valuation, also across copies. -/
theorem explicit_even_valuation {a b : ℕ} (ha : a ∈ explicitA) (hb : b ∈ explicitA)
    (hne : a ≠ b) : Even (padicValInt 2 ((a:ℤ) - b)) := by
  obtain ⟨j,u,hu,rfl⟩ := ha
  obtain ⟨k,v,hv,rfl⟩ := hb
  rcases lt_trichotomy j k with h | rfl | h
  · rw [piece_sub_lt h]; exact ⟨j, by omega⟩
  · have huv : u ≠ v := by rintro rfl; contradiction
    have h0 : (u:ℤ)-v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast huv)
    have hd : (piece j u : ℤ) - piece j v = 4^(j+1)*(2*(j:ℤ)+1)*((u:ℤ)-v) := by
      simp only [piece,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow]
      rw [pow_succ]; ring
    rw [hd, padicValInt.mul (by positivity) h0, padicValInt.mul (by positivity) (by positivity),
      val_four_pow,val_odd _ ⟨j,by ring⟩,add_zero]
    obtain ⟨z,hz⟩ := cantor_even_valuation hu hv huv
    exact ⟨j+1+z,by omega⟩
  · have hn : padicValInt 2 ((piece j u:ℤ)-piece k v) =
          padicValInt 2 ((piece k v:ℤ)-piece j u) := by
      rw [show (piece j u:ℤ)-piece k v = -((piece k v:ℤ)-piece j u) by ring]
      simp only [padicValInt, Int.natAbs_neg]
    rw [hn,piece_sub_lt h]; exact ⟨k, by omega⟩

/-- Unique sums for A and 2A, without replacing the second set by an independent construction. -/
theorem explicit_double_injective : Function.Injective
    (fun z : explicitA × explicitA => z.1.val + 2*z.2.val) := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ he
  change a.val+2*b.val=a'.val+2*b'.val at he
  by_cases h : a.val = a'.val
  · have hb : b.val = b'.val := by omega
    exact Prod.ext (Subtype.ext h) (Subtype.ext hb)
  · exfalso
    have hb : b'.val ≠ b.val := by omega
    have h0 : (b'.val:ℤ)-b.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hb)
    have hd : (a.val:ℤ)-a'.val = 2*((b'.val:ℤ)-b.val) := by omega
    obtain ⟨k,hk⟩ := explicit_even_valuation a.property a'.property h
    obtain ⟨l,hl⟩ := explicit_even_valuation b'.property b.property hb
    rw [hd,padicValInt.mul (by decide) h0,show padicValInt 2 (2:ℤ)=1 from padicValInt_self (p := 2)] at hk
    omega

end UniqueSums
