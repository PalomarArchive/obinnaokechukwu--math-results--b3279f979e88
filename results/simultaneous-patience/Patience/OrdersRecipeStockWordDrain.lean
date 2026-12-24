module
public import Patience.OrdersRecipeGeneratedExchange

/-! # Metered finite bank retirement
The storage object is a fixed finite family of bit stacks, not a
single stack with unbounded word symbols. One instruction pops one
bit from the current bank, or advances the finite bank selector
after observing the empty stack. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeStockWordDrain

abbrev Word := List Bool
abbrev Banks (n : ℕ) := Fin n → Word

structure Config (n : ℕ) where
  pc : Fin (n+1)
  bank : Banks n

def step {n : ℕ} (c : Config n) : Config n :=
  if h : c.pc.val < n then
    let i : Fin n := ⟨c.pc.val,h⟩
    match c.bank i with
    | [] => ⟨⟨c.pc.val+1,by omega⟩,c.bank⟩
    | _::rest => ⟨c.pc,Function.update c.bank i rest⟩
  else c

def run {n : ℕ} : ℕ → Config n → Config n
  | 0,c => c
  | k+1,c => run k (step c)

theorem run_add {n : ℕ} (a b : ℕ) (c : Config n) : run (a+b) c=run b (run a c) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih => rw [Nat.succ_add]; exact ih _

def start {n : ℕ} (b : Banks n) : Config n := ⟨0,b⟩

theorem actual_pop_all {n : ℕ} (p : Fin (n+1)) (h : p.val<n) (b : Banks n) :
    run ((b ⟨p.val,h⟩).length) ⟨p,b⟩=⟨p,Function.update b ⟨p.val,h⟩ []⟩ := by
  let i : Fin n := ⟨p.val,h⟩
  suffices (∀ u : Word, ∀ s : Banks n, s i=u →
      run u.length ⟨p,s⟩=⟨p,Function.update s i []⟩) from this _ b rfl
  intro u
  induction u with
  | nil =>
    intro s he
    simp only [List.length_nil,run]
    congr 1
    exact (Function.update_eq_self_iff.mpr he.symm).symm
  | cons v vs ih =>
    intro s he
    have e : step ⟨p,s⟩ = ⟨p,Function.update s i vs⟩ := by
      simp only [step,h,↓reduceDIte]
      change (match s i with | [] => _ | _::rest => _) = _
      rw [he]
    rw [List.length_cons,run,e,ih _ (Function.update_self i _ _),Function.update_idem]

theorem actual_one_bank {n : ℕ} (p : Fin (n+1)) (h : p.val<n) (b : Banks n) :
    run ((b ⟨p.val,h⟩).length+1) ⟨p,b⟩=⟨⟨p.val+1,by omega⟩,Function.update b ⟨p.val,h⟩ []⟩ := by
  rw [run_add,actual_pop_all p h]
  simp only [run,step,h,↓reduceDIte,Function.update_self]

theorem physical_drain_from {n : ℕ} (w : ℕ) (p : Fin (n+1)) (b : Banks n)
    (h : ∀ i, (b i).length≤w) (hp : ∀ i : Fin n, i.val<p.val → b i=[]) :
    ∃ k≤(n-p.val)*(w+1), run k ⟨p,b⟩=⟨⟨n,by omega⟩,fun _ => []⟩ := by
  generalize hrem : n-p.val=t
  induction t generalizing p b with
  | zero =>
    have ep : p=⟨n,by omega⟩ := Fin.ext (by change p.val=n; omega)
    have eb : b=fun _ => [] := by
      funext i
      exact hp i (by have := i.isLt; omega)
    exact ⟨0,Nat.zero_le _,by simp only [run,ep,eb]⟩
  | succ t ih =>
    have hn : p.val<n := by omega
    let i : Fin n := ⟨p.val,hn⟩
    let p' : Fin (n+1) := ⟨p.val+1,by omega⟩
    let b' := Function.update b i []
    have H : ∀ j, (b' j).length≤w := by
      intro j
      by_cases e : j=i
      · subst j
        simp only [b',Function.update_self,List.length_nil,Nat.zero_le]
      · simpa only [b',Function.update_of_ne e] using h j
    have HP : ∀ j : Fin n, j.val<p'.val → b' j=[] := by
      intro j hj
      by_cases e : j=i
      · subst j
        simp only [b',Function.update_self]
      · have hj' : j.val<p.val := by
          change j.val<p.val+1 at hj
          by_contra hh
          apply e
          exact Fin.ext (by change j.val=p.val; omega)
        simpa only [b',Function.update_of_ne e] using hp j hj'
    obtain ⟨q,hq,he⟩ := ih p' b' H HP (by change n-(p.val+1)=t; omega)
    have hlocal := actual_one_bank p hn b
    have hi := h i
    refine ⟨(b i).length+1+q,?_,by rw [run_add,hlocal]; exact he⟩
    rw [Nat.succ_mul t (w+1)]
    omega

theorem physical_drain {n : ℕ} (w : ℕ) (b : Banks n) (h : ∀ i, (b i).length≤w) :
    ∃ k≤n*(w+1), run k (start b)=⟨⟨n,by omega⟩,fun _ => []⟩ := by
  simpa only [start,Fin.val_zero,Nat.sub_zero] using
    physical_drain_from w (0 : Fin (n+1)) b h (fun i h => False.elim (Nat.not_lt_zero i.val h))

end Patience.Orders.Query.RecipeStockWordDrain
