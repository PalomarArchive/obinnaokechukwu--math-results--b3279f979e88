module

public import AdderBounds.Switch

@[expose] public section

/-! # Recovering exact output multiplicities from collision data
The histogram uses input weights so Cartesian products need only an equivalence
of collision relations. The cells theorem removes the multiplicity weight.
-/
noncomputable section
open Finset
namespace AdderBounds.Hist
variable {X Y Z : Type} [DecidableEq Y] [DecidableEq Z]
def size (s : Finset X) (f : X → Y) (y : Y) := (s.filter fun x => f x = y).card
def tally (s : Finset X) (f : X → Y) (w : ℕ → ℕ) :=
  ∑ x ∈ s, w (size s f (f x))
def profile (s : Finset X) (f : X → Y) (a b c d : ℕ) :=
  ∀ w : ℕ → ℕ, tally s f w = a * w 1 + 2*b * w 2 + 4*c * w 4 + 8*d * w 8
def counts (s : Finset X) (f : X → Y) (a b c d n : ℕ) :=
  s.card = n ∧ ∀ m : ℕ, ((s.image f).filter fun y => size s f y = m).card =
    if m=1 then a else if m=2 then b else if m=4 then c else if m=8 then d else 0
variable {s : Finset X} {f : X → Y} {a b c d n : ℕ}

private theorem collapse (w : ℕ → ℕ) :
    tally s f w = ∑ y ∈ s.image f, size s f y * w (size s f y) := by
  unfold tally
  rw [← sum_fiberwise_of_maps_to (s:=s) (t:=s.image f) (g:=f)
    (fun x hx => mem_image_of_mem f hx)]
  refine sum_congr rfl fun y _ => ?_
  have e : ∀ x ∈ s.filter (fun x => f x=y), w (size s f (f x)) = w (size s f y) :=
    fun x hx => by rw [(mem_filter.mp hx).2]
  rw [sum_congr rfl e,sum_const,smul_eq_mul]
  rfl

theorem cells (h : profile s f a b c d) (hn : n = a + 2*b + 4*c + 8*d) :
    counts s f a b c d n := by
  refine ⟨by simpa [tally,hn] using h (fun _ => 1), fun m => ?_⟩
  by_cases hm : m=0
  · subst m
    have empty : ((s.image f).filter fun y => size s f y = 0) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (show 0 < size s f (f x) from card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩).ne' he
    simp [empty]
  have h₁ := h (fun i => if i=m then 1 else 0)
  rw [collapse] at h₁
  have e : ∀ y ∈ s.image f, size s f y * (if size s f y=m then 1 else 0) =
      if size s f y=m then m else 0 := by
    intro y _
    split <;> simp_all only [mul_one,mul_zero]
  rw [sum_congr rfl e,← sum_filter,sum_const,smul_eq_mul] at h₁
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hm)
  rw [h₁]
  by_cases hm1 : m=1
  · subst m; simp
  by_cases hm2 : m=2
  · subst m; simp [mul_comm]
  by_cases hm4 : m=4
  · subst m; simp [mul_comm]
  by_cases hm8 : m=8
  · subst m; simp [mul_comm]
  simp [hm1,hm2,hm4,hm8,Ne.symm hm1,Ne.symm hm2,Ne.symm hm4,Ne.symm hm8]

theorem paired (k : X → Bool) (hit : X → Prop) [DecidablePred hit]
    (hu : ∀ x ∈ s, ∀ y ∈ s, f x = f y → k x = k y → x=y)
    (hh : ∀ x ∈ s, k x = true → (hit x ↔ ∃ y ∈ s, k y=false ∧ f y=f x))
    (hn : s.card = a + 2*b) (hc : (s.filter fun x => k x=true ∧ hit x).card=b) :
    profile s f a b 0 0 := by
  classical
  let D := s.filter fun x => k x=true ∧ hit x
  let B := D.image f
  let U := s.image f
  have hB : B ⊆ U := image_mono f (filter_subset _ _)
  have hb : B.card = b := by
    refine (card_image_of_injOn (f:=f) (s:=D) ?_).trans hc
    intro x hx y hy e
    obtain ⟨hx,hfx,_⟩ := mem_filter.mp hx
    obtain ⟨hy,hfy,_⟩ := mem_filter.mp hy
    exact hu x hx y hy e (hfx.trans hfy.symm)
  have double : ∀ z ∈ B, size s f z=2 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hfx,he⟩ := mem_filter.mp hx
    obtain ⟨y,hy,hfy,ey⟩ := (hh x hx hfx).mp he
    have hne : x≠y := fun e => by rw [e,hfy] at hfx; contradiction
    have ep : (s.filter fun w => f w=f x) = {x,y} := by
      ext w
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hw,he⟩
        cases hfw : k w
        · exact .inr (hu w hw y hy (he.trans ey.symm) (hfw.trans hfy.symm))
        · exact .inl (hu w hw x hx he (hfw.trans hfx.symm))
      · rintro (rfl|rfl)
        · exact ⟨hx,rfl⟩
        · exact ⟨hy,ey⟩
    rw [size,ep,card_pair hne]
  have single : ∀ z ∈ U \ B, size s f z=1 := by
    intro z hz
    obtain ⟨hz,hnB⟩ := mem_sdiff.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    apply card_eq_one.mpr
    refine ⟨x,?_⟩
    ext y
    rw [mem_singleton,mem_filter]
    constructor
    · rintro ⟨hy,e⟩
      apply hu y hy x hx e
      by_contra ne
      apply hnB
      cases hfx : k x <;> cases hfy : k y
      · exact (ne (hfy.trans hfx.symm)).elim
      · exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hfy,
          (hh y hy hfy).mpr ⟨x,hx,hfx,e.symm⟩⟩,e⟩
      · exact mem_image_of_mem f (mem_filter.mpr ⟨hx,hfx,
          (hh x hx hfx).mpr ⟨y,hy,hfy,e⟩⟩)
      · exact (ne (hfy.trans hfx.symm)).elim
    · rintro rfl; exact ⟨hx,rfl⟩
  have per (w : ℕ → ℕ) :
      tally s f w = (U \ B).card * w 1 + b * (2 * w 2) := by
    rw [collapse,← sum_sdiff hB]
    rw [sum_congr rfl (fun y hy => show size s f y * w (size s f y) = w 1 by
      rw [single y hy,one_mul]), sum_congr (s₁:=B) rfl
        (fun y hy => show size s f y * w (size s f y) = 2 * w 2 by rw [double y hy])]
    simp [hb]
  have eq : a + 2*b = (U \ B).card + b*2 := by
    simpa [tally,hn] using per (fun _ => 1)
  have ha : (U \ B).card=a := by omega
  intro w
  rw [per,ha]
  ring

theorem normalize {g : X → Z} (he : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y)
    (w : ℕ → ℕ) : tally s f w = tally s g w := by
  refine sum_congr rfl fun x hx => congrArg w (congrArg Finset.card ?_)
  exact filter_congr (fun y hy => he y hy x hx)

theorem product {X' : Type} (t : Finset X') (g : X' → Z) (w : ℕ → ℕ) :
    tally (s ×ˢ t) (Prod.map f g) w = tally s f (fun i => tally t g (fun j => w (i*j))) := by
  simp only [tally,sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg w ?_
  unfold size
  rw [← card_product]
  congr 1
  ext ⟨u,v⟩
  simp [and_assoc,and_left_comm,and_comm]
end AdderBounds.Hist
