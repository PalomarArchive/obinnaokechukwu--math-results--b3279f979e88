module
public import Patience.OrdersCountedStackCompiler

/-! Actual standard physical drain over a fixed finite bank inventory.
There is no dynamic list in finite control: labels are a bounded index
into the fixed machine's inventory. Every physical discard is a pop. -/
@[expose] public section
namespace Patience.Orders.Binary.InventoryDrainTM2
open Turing Function ConditionalTM2 CountedStackCompiler
variable {J V : Type} {Γ : J → Type} [DecidableEq J]
abbrev Phase (inventory : List J) := Fin (inventory.length+1)
abbrev Stacks := ∀ j,List (Γ j)
abbrev Cfg (inventory : List J) := TM2.Cfg Γ (Phase inventory) (Option V)
abbrev Stmt (inventory : List J) := TM2.Stmt Γ (Phase inventory) (Option V)

def next (inventory : List J) (i : Phase inventory) (h : i.val < inventory.length) : Phase inventory :=
  ⟨i.val+1,by omega⟩

def machine (inventory : List J) (marker : V) (i : Phase inventory) : Stmt (Γ:=Γ) (V:=V) inventory :=
  if h : i.val < inventory.length then
    .pop (inventory.get ⟨i.val,h⟩) (fun _ x=>x.map (fun _=>marker))
      (.goto (fun | none=>next inventory i h | some _=>i))
  else .halt

omit [DecidableEq J] in
theorem stack_calls (inventory : List J) (marker : V) (i : Phase inventory) :
    stackCalls (machine (Γ:=Γ) inventory marker i)≤1 := by
  unfold machine
  split
  · exact le_rfl
  · exact Nat.zero_le _

/-- One bank is drained by exactly its current length plus the real empty
check, with all other dependent stack alphabets preserved. -/
theorem drain_one (inventory : List J) (marker : V) (i : Phase inventory)
    (h : i.val < inventory.length) (s : Stacks (Γ:=Γ)) (v : Option V) :
    let j := inventory.get ⟨i.val,h⟩
    Ticks (TM2.step (machine inventory marker)) ((s j).length+1)
      ⟨some i,v,s⟩ ⟨some (next inventory i h),none,Function.update s j []⟩ := by
  dsimp only
  let j := inventory.get ⟨i.val,h⟩
  have aux : ∀ xs : List (Γ j), ∀ s : Stacks (Γ:=Γ), ∀ v : Option V, s j=xs →
      Ticks (TM2.step (machine inventory marker)) (xs.length+1)
        ⟨some i,v,s⟩ ⟨some (next inventory i h),none,Function.update s j []⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro s v e
      apply ticks_one
      have he : s inventory[i.val]=[] := e
      simp [TM2.step,machine,h,TM2.stepAux,he]
      rfl
    | cons x xs ih =>
      intro s v e
      let t := Function.update s j xs
      have he : TM2.step (machine inventory marker) ⟨some i,v,s⟩=some ⟨some i,some marker,t⟩ := by
        have hword : s inventory[i.val]=x::xs := e
        simp [TM2.step,machine,h,TM2.stepAux,hword,t,j]
      have ht : t j=xs := Function.update_self _ _ _
      have hr := ih t (some marker) ht
      have hd : Function.update t j []=Function.update s j [] := by
        funext k
        by_cases hk : k=j
        · subst k; simp [t]
        · rw [Function.update_of_ne hk,Function.update_of_ne hk]
          exact Function.update_of_ne hk _ _
      rw [hd] at hr
      simpa only [List.length_cons,Nat.succ_add,Nat.add_succ] using (Ticks.cons he hr)
  exact aux (s j) s v rfl

private theorem update_bound (s : Stacks (Γ:=Γ)) (j : J) (B : ℕ) (h : Bounded s B) :
    Bounded (Function.update s j []) B := by
  intro k
  by_cases hk : k=j
  · subst k; rw [Function.update_self]; exact Nat.zero_le _
  · rw [Function.update_of_ne hk]; exact h k

/-- Exhaust the fixed suffix of the inventory. The output is an active
terminal label, ready for a charged parent handoff. -/
theorem drain_suffix (inventory : List J) (marker : V) (n : ℕ) (i : Phase inventory)
    (hn : i.val+n=inventory.length) (B : ℕ) (s : Stacks (Γ:=Γ)) (v : Option V)
    (hBound : Bounded s B) :
    ∃ k≤n*(B+1), ∃ z : Option V, ∃ t : Stacks (Γ:=Γ),
      Ticks (TM2.step (machine inventory marker)) k ⟨some i,v,s⟩
        ⟨some ⟨inventory.length,by omega⟩,z,t⟩ ∧ Bounded t B ∧
      (∀ j, (∃ a : Fin inventory.length,i.val≤a.val ∧ inventory.get a=j) → t j=[]) ∧
      (∀ j, (∀ a : Fin inventory.length,i.val≤a.val → inventory.get a≠j) → t j=s j) := by
  induction n generalizing i s v with
  | zero =>
    have hi : i=⟨inventory.length,by omega⟩ := Fin.ext (by omega)
    rw [hi]
    refine ⟨0,by simp,v,s,.nil _,hBound,?_,fun _ _=>rfl⟩
    rintro j ⟨k,hk,_⟩
    exact False.elim (Nat.not_le_of_lt k.isLt hk)
  | succ n ih =>
    have hi : i.val < inventory.length := by omega
    let j := inventory.get ⟨i.val,hi⟩
    let t := Function.update s j []
    have hD := drain_one inventory marker i hi s v
    have hn' : (next inventory i hi).val+n=inventory.length := by change i.val+1+n=inventory.length; omega
    obtain ⟨k,hk,z,u,hU,hUB,hEmpty,hFrame⟩ :=
      ih (next inventory i hi) hn' t none (update_bound s j B hBound)
    refine ⟨(s j).length+1+k,?_,z,u,ticks_join hD hU,hUB,?_,?_⟩
    · rw [Nat.succ_mul]
      have h := hBound j
      change (s j).length≤B at h
      omega
    · intro b hb
      obtain ⟨x,hx,hxb⟩ := hb
      by_cases hgt : i.val < x.val
      · exact hEmpty b ⟨x,(show (next inventory i hi).val≤x.val by change i.val+1≤x.val; omega),hxb⟩
      · have ex : x=⟨i.val,hi⟩ := Fin.ext (by change x.val=i.val; omega)
        have eq : b=j := by rw [ex] at hxb; exact hxb.symm
        rw [eq]
        by_cases he : ∃ x : Fin inventory.length,(i.val+1)≤x.val ∧ inventory.get x=j
        · exact hEmpty j (by change ∃ x : Fin inventory.length,(i.val+1)≤x.val ∧ inventory.get x=j; exact he)
        · have hf := hFrame j (by intro x hx he'; exact he ⟨x,(show i.val+1≤x.val from hx),he'⟩)
          rw [hf]
          exact Function.update_self _ _ _
    · intro b hb
      have hne : b≠j := by intro e; exact hb ⟨i.val,hi⟩ (show i.val≤(⟨i.val,hi⟩ : Fin inventory.length).val from le_rfl) e.symm
      have hFrame' := hFrame b (fun x hx=>hb x (by change i.val+1≤x.val at hx; omega))
      exact hFrame'.trans (Function.update_of_ne hne _ _)

theorem drain_all (inventory : List J) (marker : V) (B : ℕ)
    (s : Stacks (Γ:=Γ)) (v : Option V) (hBound : Bounded s B) :
    ∃ k ≤ inventory.length*(B+1), ∃ z : Option V, ∃ t : Stacks (Γ:=Γ),
      Ticks (TM2.step (machine inventory marker)) k ⟨some 0,v,s⟩
        ⟨some ⟨inventory.length,by omega⟩,z,t⟩ ∧ Bounded t B ∧
      (∀ j,j∈inventory → t j=[]) ∧
      (∀ j,j∉inventory → t j=s j) := by
  obtain ⟨k,hk,z,t,hT,hB,hE,hF⟩ := drain_suffix inventory marker inventory.length 0
    (by change 0+inventory.length=inventory.length; omega) B s v hBound
  refine ⟨k,hk,z,t,hT,hB,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hj
    exact hE j ⟨i,Nat.zero_le _,hi⟩
  · intro j hj
    exact hF j (fun i _ e=>hj (by rw [←e]; exact List.get_mem _ _))
end Patience.Orders.Binary.InventoryDrainTM2
