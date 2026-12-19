module

public import AdderBounds.GraphCodes

@[expose] public section

/-! # The two-edge worked example with 40,950 distinct sums -/

open Finset
namespace AdderBounds.Graph.Parallel
abbrev A := Fin 15 × Bool
abbrev B := Fin 16
def allowed (m n x y : Bool) : Prop :=
  (x=true → m=true) ∧ (y=true → n=true) ∧ (m=true → n=true → x=true → y=true)
instance (m n x y : Bool) : Decidable (allowed m n x y) := by unfold allowed; infer_instance
def active (x : A) := decide (x.1 ∈ two.active)
def flags := univ.filter fun p : A × A => allowed (active p.1) (active p.2) p.1.2 p.2.2
def scores := univ.filter fun p : B × B =>
  two.score p.1 + two.score p.2 = if two.mark p.1 ∧ two.mark p.2 then 1 else 0
def first (p : ↥flags) : Word 12 (Fin 2) :=
  Fin.append (bits6 (a2 p.val.1.1 p.val.1.2)) (bits6 (a2 p.val.2.1 p.val.2.2))
def last (p : ↥scores) : Word 12 (Fin 2) :=
  Fin.append (bits6 (b2 p.val.1)) (bits6 (b2 p.val.2))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem counts : flags.card = 315 ∧ scores.card = 130 := by decide +kernel

private theorem order : ∀ a b i j r s : Bool, allowed a b i j → allowed a b r s →
    bitZ i + bitZ j = bitZ r + bitZ s → i=r ∧ j=s := by decide

private theorem read (p q : A) (i j : B) (hp : p.2 = true → active p = true)
    (hq : q.2 = true → active q = true)
    (h : ∀ x, (bits6 (a2 p.1 p.2) x).val + (bits6 (b2 i) x).val =
      (bits6 (a2 q.1 q.2) x).val + (bits6 (b2 j) x).val) :
    active p = active q ∧ two.mark i = two.mark j ∧
      bitZ p.2 + two.score i = bitZ q.2 + two.score j ∧ (p.2=q.2 → p=q ∧ i=j) := by
  have h₀ := two_valid (p.1,p.2,i,()) (q.1,q.2,j,()) (fun hf => of_decide_eq_true (hp hf))
    (fun hf => of_decide_eq_true (hq hf)) (funext h)
  refine ⟨congrArg Prod.fst h₀.1,congrArg (fun z => z.2.1) h₀.1,
    congrArg (fun z => z.2.2) h₀.1,fun he => ?_⟩
  have hh := h₀.2 he
  exact ⟨Prod.ext (Prod.mk.inj hh).1 he,congrArg (fun z => z.2.2.1) hh⟩

theorem unique : Function.Injective (plus2 first last) := by
  rintro ⟨⟨⟨p,q⟩,hp⟩,⟨⟨i,j⟩,hi⟩⟩ ⟨⟨⟨r,s⟩,hr⟩,⟨⟨l,m⟩,hl⟩⟩ h
  simp only [flags,scores,mem_filter,mem_univ,true_and] at hp hi hr hl
  obtain ⟨a,b,c,d⟩ := read p r i l hp.1 hr.1 (by
    intro x
    simpa only [plus2,first,last,Fin.append,Fin.addCases_left] using congrFun h (Fin.castAdd 6 x))
  obtain ⟨e,f,g,k⟩ := read q s j m hp.2.1 hr.2.1 (by
    intro x
    simpa only [plus2,first,last,Fin.append,Fin.addCases_right] using congrFun h (Fin.natAdd 6 x))
  rw [←a,←e] at hr
  rw [b,f] at hi
  obtain ⟨h₁,h₂⟩ := order _ _ _ _ _ _ hp hr (by omega)
  obtain ⟨rfl,rfl⟩ := d h₁
  obtain ⟨rfl,rfl⟩ := k h₂
  rfl

theorem parallel : ∃ M : Books 2 12, ZeroError M ∧ Fintype.card (Message M) = 40950 := by
  have h := binary2 first last unique (by rw [Fintype.card_coe,Fintype.card_coe,counts.1,counts.2]; decide)
  rw [Fintype.card_coe,Fintype.card_coe,counts.1,counts.2] at h
  exact h

end AdderBounds.Graph.Parallel
