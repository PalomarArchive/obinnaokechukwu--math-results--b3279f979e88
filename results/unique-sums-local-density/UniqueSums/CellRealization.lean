module

public import UniqueSums.WordRealization

@[expose] public section

/-! # Counting the realized words, including repetitions of the same request type
Map (extra depth, actual request copy, free suffix) into the target cell. The injection
uses compatibility at the height endpoint to recover the individual request before recovering
the top word. An exact floor telescoping gives the desired cell count. -/
namespace UniqueSums
open scoped BigOperators Classical
namespace BitSchedule
variable {r : ℕ} {o : ℕ→Fin r} {i : Fin r} {m : ℕ→ℕ→ℕ} (E : BitSchedule o i m)

theorem realized_cell (n k j : ℕ) (hk : 1≤k) (hkn : k≤n) (hj : j<2^k)
    (hm : ∀ l,1≤l → 2*m n (l+1)≤m n l) (hend : m n (n+1)=0) :
    m n k ≤ (dyadicCell E.outputs n k j).card := by
  classical
  let B := n+1-k
  let D := (q : Fin B) × (Fin (excess m n (k+q.val)) × Fin (2^q.val))
  let req := fun x : D => (⟨⟨n,k+x.1.val,x.2.1.val⟩,by
    have hq := x.1.isLt; change x.1.val<n+1-k at hq
    change 1≤k+x.1.val ∧ k+x.1.val≤n ∧ _; exact ⟨by omega,by omega,x.2.1.isLt⟩⟩ : Request m)
  let word := fun x : D => (2^x.1.val)*j+x.2.2.val
  let f := fun x : D => E.encode (E.wordInput (req x) (word x))
  have hword (x : D) : word x<2^(rk (req x)) := by
    change 2^x.1.val*j+x.2.2.val<2^(k+x.1.val)
    have hy := x.2.2.isLt
    rw [pow_add,mul_comm (2^k) _]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hy _)
      (by simpa [Nat.mul_add] using Nat.mul_le_mul_left (2^x.1.val) (show j+1≤2^k by omega))
  have quot (x : D) : f x/2^(reqTop (req x))=word x := E.word_quotient _ (hword x)
  have hmem (x : D) : f x∈dyadicCell E.outputs n k j := by
    have hq := x.1.isLt; change x.1.val<n+1-k at hq
    have hsum : reqTop (req x)+x.1.val=n-k := by change n-(k+x.1.val)+x.1.val=n-k; omega
    have hh : f x/2^(n-k)=j := by
      rw [←hsum,pow_add,←Nat.div_div_eq_div_mul,quot]
      change (2^x.1.val*j+x.2.2.val)/2^x.1.val=j
      rw [Nat.mul_add_div (by positivity),Nat.div_eq_of_lt x.2.2.isLt,Nat.add_zero]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_,?_⟩,E.word_positive _ _,_,rfl⟩
    · exact (Nat.le_div_iff_mul_le (by positivity)).mp hh.ge
    · exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  let F := fun x : D => (⟨f x,hmem x⟩ : dyadicCell E.outputs n k j)
  have hinj : Function.Injective F := by
    rintro ⟨q,z,v⟩ ⟨q',z',v'⟩ he
    have hval : f ⟨q,z,v⟩=f ⟨q',z',v'⟩ := congrArg Subtype.val he
    have hreq := E.same_height_unique (a:=req ⟨q,z,v⟩) (b:=req ⟨q',z',v'⟩) rfl
      (E.word_active _ _) (E.word_active _ _) hval
    have hdepth := congrArg rk hreq
    change k+q.val=k+q'.val at hdepth
    have hq : q=q' := Fin.ext (by omega)
    subst q'
    have hcopy := congrArg (fun a : Request m => a.val.2.2) hreq
    have hz : z=z' := Fin.ext hcopy; subst z'
    have hw := (quot ⟨q,z,v⟩).symm.trans ((congrArg (fun t => t/2^(reqTop (req ⟨q,z,v⟩))) hval).trans (quot ⟨q,z,v'⟩))
    change 2^q.val*j+v.val=2^q.val*j+v'.val at hw
    have hv : v=v' := Fin.ext (by omega); subst v'; rfl
  have hcard := Fintype.card_le_of_injective F hinj
  change Fintype.card ((q : Fin B) × (Fin _ × Fin _)) ≤ _ at hcard
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at hcard
  have ht := split_requests (m n) hm hk B
  have H : k+B=n+1 := by dsimp [B]; omega
  rw [H,hend,mul_zero,add_zero] at ht
  rw [←ht]
  calc _ = ∑ q : Fin B, excess m n (k+q.val)*2^q.val := by
         rw [Fin.sum_univ_eq_sum_range (fun q : ℕ => excess m n (k+q)*2^q) B]; apply Finset.sum_congr rfl; intro q _; exact Nat.mul_comm ..
       _ ≤ _ := hcard

end BitSchedule
end UniqueSums
