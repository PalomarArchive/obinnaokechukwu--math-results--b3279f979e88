module
public import Patience.OrdersBinaryPositive

/-! # Metered factor widths and mixed-radix suffix products
A selected factor list carries no unit-cost size oracle. For each variable
Paley factor compute its actual size by bounded repeated multiplication;
the right-to-left scan caches each suffix width once. -/
@[expose] public section
namespace Patience.Orders.Query
open Binary

def widthPrice (w T : ℕ) := (T+1)*(w*(15*w))+14*w

def sizeRun (w : ℕ) : Factor → ℕ × ℕ
  | .two => (2,0)
  | .thirtySix => (36,0)
  | .paley j =>
    let t := plus w (2*j) 1
    let c := powW w 3 t.1
    let z := plus w c.1 1
    (z.1,t.2+c.2+z.2)

theorem sizeRun_spec (w T : ℕ) (f : Factor) (hf : size f<2^w)
    (hmax : ∀ j, f=.paley j → 3^(2*j+1)≤T) :
    (sizeRun w f).1=size f ∧ (sizeRun w f).2≤widthPrice w T+14*w := by
  cases f with
  | two => exact ⟨rfl,Nat.zero_le _⟩
  | thirtySix => exact ⟨rfl,Nat.zero_le _⟩
  | paley j =>
    have h := hmax j rfl
    have ha := (Nat.lt_pow_self (n:=2*j+1) (by decide : 1<3)).le
    have hw : 3^(2*j+1)<2^w := by simp [size] at hf; omega
    have e : 2*j+1<2^w := ha.trans_lt hw
    have h3 : 3<2^w := by
      exact ((show 3≤3^(2*j+1) from by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<3) (show 1≤2*j+1 by omega)).trans_lt hw)
    simp only [sizeRun,plus_spec e,powW_spec w 3 (2*j+1) (by decide) h3 hw,plus_spec (show 3^(2*j+1)+1<2^w from hf),size,true_and]
    have hb := Nat.mul_le_mul_right (w*(15*w)) (ha.trans h : 2*j+1≤T)
    unfold widthPrice
    have hbt := Nat.mul_le_mul_right (w*(15*w)) (show 2*j+1≤T+1 by omega)
    omega

/-- Each factor is annotated with its own width and the following suffix
width. The representation stores all the numbers needed by sign queries. -/
def radices : List Factor → List (Factor × ℕ × ℕ)
  | [] => []
  | f::fs => (f,size f,width fs)::radices fs

def widthsRun (w : ℕ) : List Factor → (ℕ × List (Factor × ℕ × ℕ)) × ℕ
  | [] => ((1,[]),0)
  | f::fs =>
    let u := widthsRun w fs
    let s := sizeRun w f
    let t := mulW w s.1 u.1.1
    ((t.1,(f,s.1,u.1.1)::u.1.2),u.2+s.2+t.2)

theorem widthsRun_spec (w T : ℕ) (fs : List Factor) (hf : width fs<2^w)
    (hmax : ∀ j, Factor.paley j∈fs → 3^(2*j+1)≤T) :
    (widthsRun w fs).1=(width fs,radices fs) ∧ (widthsRun w fs).2≤fs.length*(widthPrice w T+14*w+w*(15*w)) := by
  induction fs with
  | nil => simp [widthsRun,width,radices]
  | cons f fs ih =>
    have hh : size f*width fs<2^w := hf
    have hs := (Nat.le_mul_of_pos_left (width fs) (size_pos f)).trans_lt hh
    have hff := (Nat.le_mul_of_pos_right (size f) (width_pos fs)).trans_lt hh
    obtain ⟨hv,hc⟩ := ih hs (fun j hj => hmax j (List.mem_cons_of_mem _ hj))
    obtain ⟨he,hb⟩ := sizeRun_spec w T f hff (fun j h => hmax j (h ▸ List.mem_cons_self))
    simp only [widthsRun,hv,he,mulW_spec hff hs hh,width,radices,true_and,List.length_cons]
    rw [Nat.succ_mul fs.length (widthPrice w T+14*w+w*(15*w))]
    exact (Nat.add_le_add_right (Nat.add_le_add hc hb) _).trans_eq (Nat.add_assoc ..)

end Patience.Orders.Query
