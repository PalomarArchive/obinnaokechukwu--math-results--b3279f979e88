module

public import Shellsort.TwoLayerSort

@[expose] public section

/-! # The actual two-layer Pratt pass
The layer is a fixed list of concrete position comparators, colored by the
parity of the source position's quotient by h. Endpoints within each color
are disjoint, and together the two colors visit every distance-h pair.
-/
open Finset
namespace Shellsort.Pratt
variable {n h : ℕ}

def edgeAt (x : Fin (n-h)) : Gate n h where
  lo := ⟨x.val, by have := x.isLt; omega⟩
  hi := ⟨x.val+h, by have := x.isLt; omega⟩
  step := rfl

def starts (n h v : ℕ) : Finset (Fin (n-h)) := univ.filter fun x => (x.val/h)%2=v

theorem endpoint_disjoint (hp : 0<h) (v : ℕ) (x y : Fin (n-h))
    (hx : x∈starts n h v) (hy : y∈starts n h v) (hne : x≠y) :
    [(@edgeAt n h x).lo,(edgeAt x).hi].Disjoint [(@edgeAt n h y).lo,(edgeAt y).hi] := by
  have hcx := (mem_filter.1 hx).2
  have hcy := (mem_filter.1 hy).2
  have hneq : x.val≠y.val := fun hh => hne (Fin.ext hh)
  have nx : x.val+h≠y.val := by intro HH; rw [←HH,Nat.add_div_right _ hp] at hcy; omega
  have ny : y.val+h≠x.val := by intro HH; rw [←HH,Nat.add_div_right _ hp] at hcx; omega
  apply List.disjoint_left.2
  intro a ha ha'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha ha'
  rcases ha with ha|ha <;> rcases ha' with hb|hb <;> rw [ha] at hb <;>
    have H := congrArg Fin.val hb <;> dsimp [edgeAt] at H <;> omega

noncomputable def layer (n h : ℕ) (hp : 0<h) (v : ℕ) : Layer n h where
  gates := (starts n h v).toList.map edgeAt
  disjoint := by
    apply List.nodup_flatMap.2
    constructor
    · intro e he; obtain ⟨x,_,rfl⟩ := List.mem_map.1 he
      have hh : (@edgeAt n h x).lo ≠ (edgeAt x).hi := by
        intro H; have he := congrArg Fin.val H; dsimp [edgeAt] at he; omega
      simpa using hh
    · rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (starts n h v).nodup_toList
      intro x y hx hy hne
      exact endpoint_disjoint hp v x y (mem_toList.1 hx) (mem_toList.1 hy) hne

/-- The network building block; both layers are fixed independently of the input. -/
noncomputable def pass (n h : ℕ) (hp : 0<h) (hn : h<n) : Pass n where
  gap := h
  pos := hp
  lt_size := hn
  layers := [layer n h hp 0,layer n h hp 1]

@[simp] theorem pass_gap (hp : 0<h) (hn : h<n) : (pass n h hp hn).gap=h := rfl

theorem pass_depth (hp : 0<h) (hn : h<n) : (pass n h hp hn).depth=2 := rfl

theorem pass_size (hp : 0<h) (hn : h<n) : (pass n h hp hn).size≤n := by
  have hh := (pass n h hp hn).size_le_layers
  rw [pass_depth] at hh; omega

/-- This exact circuit completes its h-sort whenever the doubled and tripled
orders hold, over arbitrary linearly ordered keys. -/
theorem pass_sorts {α : Type*} [LinearOrder α] (hp : 0<h) (hn : h<n) {A : Fin n → α}
    (h₂ : GapOrdered (2*h) A) (h₃ : GapOrdered (3*h) A) :
    GapOrdered h ((pass n h hp hn).eval A) := by
  apply scans_sort_wide _ hp _ (wide_of_two_three hp h₂ h₃)
  intro i j he
  let x : Fin (n-h) := ⟨i.val,by have := j.isLt; omega⟩
  refine ⟨edgeAt x,?_,Fin.ext rfl,Fin.ext he.symm⟩
  change edgeAt x ∈ (layer n h hp 0).gates ++ ((layer n h hp 1).gates ++ [])
  have mem (v : ℕ) (hv : (x.val/h)%2=v) : edgeAt x ∈ (layer n h hp v).gates := by
    apply List.mem_map.2
    exact ⟨x,mem_toList.2 (mem_filter.2 ⟨mem_univ _,hv⟩),rfl⟩
  simp only [List.append_nil,List.mem_append]
  rcases Nat.mod_two_eq_zero_or_one (x.val/h) with h0|h1
  · exact Or.inl (mem _ h0)
  · exact Or.inr (mem _ h1)

end Shellsort.Pratt
