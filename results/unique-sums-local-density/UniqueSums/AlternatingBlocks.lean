module

public import UniqueSums.SupportSets

@[expose] public section

/-! # The periodic block split, counted at every height
In one period of length 4m the first and last m bits belong to A, and the middle
2m bits to B. Thus the concatenated sequence starts with m A bits and then alternates
full blocks of length 2m, as in the manuscript. -/
namespace UniqueSums.Extremal
open scoped Classical

def blockSet (m : ℕ) : Set ℕ := {j | j%(4*m)<m ∨ 3*m≤j%(4*m)}

theorem positions_succ (S : Set ℕ) (n : ℕ) : (positions S (n+1)).card=(positions S n).card+if n∈S then 1 else 0 := by
  classical
  unfold positions; rw [Finset.range_add_one,Finset.filter_insert]; split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private theorem mod_step (n M : ℕ) (hM : 0<M) :
    (n+1)%M=(if n%M+1<M then n%M+1 else 0) ∧
    (n+1)/M=(if n%M+1<M then n/M else n/M+1) := by
  let t:=n%M; let q:=n/M
  have ht : t<M := Nat.mod_lt _ hM
  have he : n+1=(t+1)+M*q := by have h:=Nat.div_add_mod n M; dsimp [t,q]; omega
  rw [he,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hM]
  by_cases H : t+1<M
  · simp only [show n%M+1<M from H,ite_true,Nat.mod_eq_of_lt H,Nat.div_eq_of_lt H,zero_add]
    exact ⟨rfl,rfl⟩
  · have H' : t+1=M := by omega
    simp [show ¬n%M+1<M from H,H',Nat.div_self hM,q,Nat.add_comm]

theorem block_count (m : ℕ) (hm : 0<m) (n : ℕ) :
    (positions (blockSet m) n).card=2*m*(n/(4*m))+min (n%(4*m)) m+(n%(4*m)-3*m) := by
  induction n with
  | zero => simp [positions]
  | succ n ih =>
    rw [positions_succ,ih]; obtain ⟨hb,hq⟩ := mod_step n (4*m) (by omega)
    rw [hb,hq]
    have hr:= Nat.mod_lt n (show 0<4*m by omega)
    simp only [blockSet,Set.mem_ofPred_eq]
    by_cases ha : n%(4*m)<m ∨ 3*m≤n%(4*m) <;> by_cases hb : n%(4*m)+1<4*m <;> simp only [ha,hb,ite_true,ite_false,mul_add,mul_one] <;> omega

theorem complementary_counts (S : Set ℕ) (n : ℕ) :
    (positions S n).card+(positions Sᶜ n).card=n := by
  classical
  simpa [positions] using (Finset.card_filter_add_card_filter_not (s:=Finset.range n) (p:=(·∈S)))

theorem block_balance (m : ℕ) (hm : 0<m) (n : ℕ) :
    n≤2*(positions (blockSet m) n).card+m ∧ n≤2*(positions (blockSet m)ᶜ n).card+m := by
  have H := complementary_counts (blockSet m) n
  have he := Nat.div_add_mod n (4*m)
  rw [block_count m hm] at H ⊢
  have hq : 4*m*(n/(4*m))=2*(2*m*(n/(4*m))) := by ring
  have hmod := Nat.mod_lt n (show 0<4*m by omega)
  omega

theorem block_stop (m : ℕ) (hm : 0<m) (j : ℕ) :
    let n := (4*j+3)*m
    n∈blockSet m ∧ ∀ k∈positions (blockSet m) n,k<n-2*m := by
  let n:=(4*j+3)*m
  have he : n=3*m+(4*m)*j := by dsimp [n]; ring
  have hmod : n%(4*m)=3*m := by rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  refine ⟨Or.inr (le_of_eq hmod.symm),?_⟩
  intro k hk; obtain ⟨hk,hc⟩:=Finset.mem_filter.mp hk
  have hk' : k<n := Finset.mem_range.mp hk
  change k%(4*m)<m ∨ 3*m≤k%(4*m) at hc
  by_contra! hr
  have hk1 : (4*m)*j≤k := by omega
  have hk2 : k=(k-4*m*j)+(4*m)*j := by omega
  have hrem : k%(4*m)=k-4*m*j := by
    conv_lhs => rw [hk2,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  omega

end UniqueSums.Extremal
