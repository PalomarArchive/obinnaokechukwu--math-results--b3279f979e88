module
/-
Adapted from Butson Towers, commit 6e57f674312be145bea45dc99ca57f6bf7a66183.
MIT License

Copyright (c) 2020 Sasha Kolpakov
Copyright (c) 2026 OpenAI

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
public import Patience.ButsonShortIntervalInsertionWindows
public import Patience.ButsonShortIntervalInsertionGram
public import Patience.ButsonShortIntervalInsertionSupport

@[expose] public section

/-! Inserting the middle packet between two colour-selected copies of the
exterior packet gives length 2a+b at twice the product of the input widths. -/

namespace ButsonTowers.ShortIntervalPacket
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {a b n : ℕ}

private theorem reindex_gram (A : Fin n → Matrix ι ι ℚ) (e : κ ≃ ι) (s : ℕ)
    (gram : word (fun i => (A i).transpose) (-1)*word A 1=(s:ℕ)) :
    word (fun i => ((A i).submatrix e e).transpose) (-1)
      * word (fun i => (A i).submatrix e e) 1 = (s:ℕ) := by
  let h := (Matrix.reindexRingEquiv ℚ e.symm).toRingHom
  let f := AddMonoidAlgebra.mapRingHom ℤ h
  have fw (B : Fin n → Matrix ι ι ℚ) (k : ℤ) :
      f (word B k) = word (fun i => (B i).submatrix e e) k := by
    unfold word
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact AddMonoidAlgebra.mapRingHom_single h _ _
  have := congrArg f gram
  rw [map_mul,map_natCast,fw,fw] at this
  exact this

private theorem unitMixer (v : ℕ) :
    ∃ C : Matrix (Fin (2^v)×Fin 2) (Fin (2^v)×Fin 2) ℚ,
      twoSidedColours C ∧ C.transpose*C=(2:ℚ) • 1 := by
  obtain ⟨u,pos,hu,s,sc⟩ := ShortIntervalBound.packetAt_widen
    (show 1≤v+1 by omega) ShortIntervalBound.packetAt_unit
  have : v=u := by omega
  subst u
  let _ := pos
  refine ⟨s.taps 0,⟨s.colours 0,sc 0⟩,?_⟩
  have singleton : (Finset.univ : Finset (ZMod 1)) = {0} := by
    ext j
    exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim j 0),fun _ => Finset.mem_univ _⟩
  have gram := s.energy
  rw [singleton,Finset.sum_singleton] at gram
  simpa only [Nat.cast_one,mul_one] using gram

private theorem selected_colours (C V : Matrix (ι×Fin 2) (ι×Fin 2) ℚ)
    (c : Fin 2) (hc : twoSidedColours C) (hv : twoSidedColours V) :
    twoSidedColours (C*colourProjection c*V) := by
  rw [rational_projected_tap]
  exact ⟨productTap_colours _ _ hc.1 hv.1 c,by
    rw [productTap_transpose]
    exact productTap_colours _ _ hv.2 hc.2 c⟩

private theorem window_support {v u : ℕ}
    (C : Matrix (Fin (2^v)×Fin 2) (Fin (2^v)×Fin 2) ℚ)
    (V : Fin a → Matrix (Fin (2^v)×Fin 2) (Fin (2^v)×Fin 2) ℚ)
    (W : Fin b → Matrix (Fin (2^u)×Fin 2) (Fin (2^u)×Fin 2) ℚ)
    (hc : twoSidedColours C) (hv : ∀ i, twoSidedColours (V i)) (hw : ∀ i, twoSidedColours (W i))
    (i : Fin (2*a+b)) :
    twoSidedColours ((insertionTap (exteriorWindow b C V) (middleWindow a W) i).submatrix
      (insertionAxis v u) (insertionAxis v u)) := by
  apply insertion_opposite_support
  obtain ⟨j,rfl⟩ := (windowIndex a b).surjective i
  rcases j with k | (k | k)
  · left
    simpa only [middleWindow,exteriorWindow,windowRev_left,windowPaste_left,windowPaste_right,
      true_and] using And.intro (selected_colours C (V k) 0 hc (hv k))
        (selected_colours C (V k.rev) 1 hc (hv k.rev))
  · right
    simpa only [middleWindow,exteriorWindow,windowRev_middle,windowPaste_middle,true_and]
      using And.intro (hw k) (hw k.rev)
  · left
    simpa only [middleWindow,exteriorWindow,windowRev_right,windowPaste_right,windowPaste_left,
      true_and] using And.intro (selected_colours C (V k) 1 hc (hv k))
        (selected_colours C (V k.rev) 0 hc (hv k.rev))

theorem insertion_certificate {v u : ℕ} [NeZero a] [NeZero b] (s : Certificate a v)
    (t : Certificate b u) (sc : ∀ i, twoColours (s.taps i).transpose)
    (tc : ∀ i, twoColours (t.taps i).transpose) :
    ∃ f : Certificate (2*a+b) (v+u+2), ∀ i, twoColours (f.taps i).transpose := by
  let V := fun i => s.taps ((times a).symm i)
  let W := fun i => t.taps ((times b).symm i)
  obtain ⟨C,hc,hC⟩ := unitMixer v
  let Z := insertionTap (exteriorWindow b C V) (middleWindow a W)
  let e := insertionAxis v u
  let F := fun i => (Z (times (2*a+b) i)).submatrix e e
  have zgram : word (fun i => (Z i).transpose) (-1)*word Z 1 = (2*(2*a+b):ℕ) := by
    have ha := NeZero.pos a
    have hb := NeZero.pos b
    have raw := insertion_word_gram (exteriorWindow b C V) (middleWindow a W)
      (α:=4*(a:ℚ)) (β:=2*(b:ℚ)) (ha:=by positivity) (hb:=by positivity)
      (eg:=exterior_gram C V b hC (finite_gram s)) (wg:=middle_gram a W (finite_gram t))
    rw [show 4*(a:ℚ)+2*(b:ℚ) = ((2*(2*a+b):ℕ):ℚ) by push_cast; ring] at raw
    exact raw.trans (as_single _)
  have gram : adjointSeries F * series F = AddMonoidAlgebra.single 0 ((2*((2*a+b:ℕ):ℚ)) • 1) := by
    unfold F
    rw [word_adjoint (fun i => (Z i).submatrix e e),word_series (fun i => (Z i).submatrix e e),
      reindex_gram Z e _ zgram,←as_single]
    push_cast
    rfl
  have support (i : ZMod (2*a+b)) : twoSidedColours (F i) :=
    window_support C V W hc (fun j => ⟨s.colours _,sc _⟩) (fun j => ⟨t.colours _,tc _⟩) _
  refine ⟨⟨F,fun i => (support i).1,?_,?_⟩,fun i => (support i).2⟩
  · rw [←coeff_energy,gram]
    simp
  · intro d ne
    rw [←coeff_forward F d ne,gram,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne]
    exact_mod_cast ((ZMod.val_ne_zero d).mpr ne)

end
end ButsonTowers.ShortIntervalPacket

namespace ButsonTowers.ShortIntervalBound

theorem packetAt_insert {w u a b : ℕ} (pa : PacketAt w a) (pb : PacketAt u b) :
    PacketAt (w+u+1) (2*a+b) := by
  obtain ⟨v,ap,rfl,s,sc⟩ := pa
  obtain ⟨x,bp,rfl,t,tc⟩ := pb
  let _ := ap
  let _ := bp
  obtain ⟨f,hf⟩ := ShortIntervalPacket.insertion_certificate s t sc tc
  exact ⟨v+x+2,inferInstance,by omega,f,hf⟩

end ButsonTowers.ShortIntervalBound
