module
public import Patience.OrdersTensorRemainderPair

/-! # The exact two existing tail banks, with actual old divisor drain -/
@[expose] public section
namespace Patience.Orders.Query.TensorRemainderPairMachine

open Patience.Orders.Binary

theorem step_place (l : Bool) (c : Config) (z : TensorRemainderMachine.Config) (h : z.phase≠.done) :
    step (place l c z)=place l c (TensorRemainderMachine.step z) := by
  cases z with
  | mk p xs ts =>
    cases p <;> simp_all [step,place,bank_write,write_same]

theorem trim_done_stable (n : ℕ) (c : TensorRemainderMachine.Config)
    (h : c.phase=.done) : TensorRemainderMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : TensorRemainderMachine.step c=c := by
      cases c with | mk p xs ts => cases xs <;> cases ts <;> simp_all [TensorRemainderMachine.step]
    rw [TensorRemainderMachine.run,e,ih]

theorem lift_trim (n : ℕ) (l : Bool) (c : Config) (z q : TensorRemainderMachine.Config)
    (h : TensorRemainderMachine.run n z=q) :
    ∃ k≤n, run k (place l c z)=place l c q := by
  induction n generalizing z with
  | zero => exact ⟨0,le_rfl,congrArg (place l c) h⟩
  | succ n ih =>
    by_cases hd : z.phase=.done
    · have e := (trim_done_stable (n+1) z hd).symm.trans h
      exact ⟨0,Nat.zero_le _,congrArg (place l c) e⟩
    · obtain ⟨k,hk,he⟩ := ih (TensorRemainderMachine.step z) h
      exact ⟨k+1,by omega,by simpa only [run,step_place l c z hd] using he⟩

/-- Divisor drain visits the actual old bank; all other banks are fixed. -/
theorem drain_divisor (c : Config) (xs : List Bool) :
    run (xs.length+1) {c with phase := .divisor,body := {c.body with divisor := xs}} =
      {c with phase := .done,body := {c.body with divisor := []}} := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons]
    change run (xs.length+1) {c with phase := .divisor,body := {c.body with divisor := xs}}=_
    exact ih

/-- Physical cleanup of exactly the two divider remainders and shared divisor,
from a returned mixed-radix head. The old factor machine, input stream,
other divider fields, and accumulator are unchanged. -/
theorem exact_head_banks {w i j d : ℕ} (hi : i<2^w) (hj : j<2^w)
    (s : Bool) (src : List TensorStreamMachine.Symbol) (c : RadixFactorHeadMachine.Config)
    (hL : c.divL.remainder=bits (w+1) i) (hR : c.divR.remainder=bits (w+1) j)
    (hD : c.divisor=bits (w+1) d) :
    ∃ n≤price w,
      run n (start s src c)=
        ⟨.done,s,src,{write false (write true c (bits w i)) (bits w j) with divisor := []},[]⟩ := by
  let p := TensorRemainderMachine.price w
  let base := start s src c
  let zL : TensorRemainderMachine.Config := ⟨.read,bits (w+1) i,[]⟩
  let qL : TensorRemainderMachine.Config := ⟨.done,bits w i,[]⟩
  let cL := write true c (bits w i)
  have hsL : place true base zL=base := by
    have e : write true c (bits (w+1) i)=c := by rw [←hL]; exact write_self true c
    change (⟨.trim true .read,s,src,write true c (bits (w+1) i),[]⟩ : Config)=_
    rw [e]
    rfl
  obtain ⟨n,hn,eL⟩ := lift_trim p true base zL qL (TensorRemainderMachine.canonical_input hi)
  rw [hsL] at eL
  let mid : Config := ⟨.trim false .read,s,src,cL,[]⟩
  have hSh : run 1 (place true base qL)=mid := rfl
  let zR : TensorRemainderMachine.Config := ⟨.read,bits (w+1) j,[]⟩
  let qR : TensorRemainderMachine.Config := ⟨.done,bits w j,[]⟩
  let cR := write false cL (bits w j)
  have hsR : place false mid zR=mid := by
    have e : write false cL (bits (w+1) j)=cL := by
      have b : bits (w+1) j=bank false cL := hR.symm
      rw [b,write_self]
    change (⟨.trim false .read,s,src,write false cL (bits (w+1) j),[]⟩ : Config)=_
    rw [e]
  obtain ⟨m,hm,eR⟩ := lift_trim p false mid zR qR (TensorRemainderMachine.canonical_input hj)
  rw [hsR] at eR
  let rest : Config := ⟨.divisor,s,src,cR,[]⟩
  have hRest : run 1 (place false mid qR)=rest := rfl
  have hr : {rest with phase := .divisor,body := {rest.body with divisor := bits (w+1) d}}=rest := by
    have e : cR.divisor=bits (w+1) d := hD
    change (⟨.divisor,s,src,{cR with divisor := bits (w+1) d},[]⟩ : Config)=_
    rw [←e]
  have hd := drain_divisor rest (bits (w+1) d)
  rw [bits_length,hr] at hd
  refine ⟨n+1+m+1+(w+1+1),by unfold price; omega,?_⟩
  rw [run_add (n+1+m+1) (w+1+1),run_add (n+1+m) 1,run_add (n+1) m,run_add n 1,
    eL,hSh,eR,hRest,hd]

end Patience.Orders.Query.TensorRemainderPairMachine
