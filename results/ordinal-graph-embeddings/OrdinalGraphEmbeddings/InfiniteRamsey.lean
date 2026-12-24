module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.OrderIsoNat

/-! # Infinite Ramsey for finite subsets of the naturals

The global and source-local colouring formulations provide the finite-colour
infinite Ramsey dependency of the ordinal graph manuscript. -/

public section
universe u

namespace OrdinalGraphEmbeddings

private structure RamseyThinning {C : Type u} (k : ℕ)
    (color : {B : Finset ℕ // B.card = k + 1} → C) (T : Set ℕ) where
  head : ℕ
  headMem : head ∈ T
  tail : Set ℕ
  tailSub : tail ⊆ T \ Set.Iic head
  tailInfinite : tail.Infinite
  shade : C
  stable : ∀ (B : Finset ℕ) (hB : B.card = k) (hHead : head ∉ B),
    (↑B : Set ℕ) ⊆ tail →
    color ⟨insert head B, (Finset.card_insert_of_notMem hHead).trans (congrArg (· + 1) hB)⟩ = shade

/-- A finite colouring of natural k-sets has an infinite monochromatic subset of any infinite set. -/
theorem infiniteRamsey {C : Type u} [Finite C] (k : ℕ) (S : Set ℕ) (hS : S.Infinite)
    (color : {B : Finset ℕ // B.card = k} → C) :
    ∃ M : Set ℕ, M ⊆ S ∧ M.Infinite ∧ ∃ q : C,
      ∀ (B : Finset ℕ) (hB : B.card = k), (↑B : Set ℕ) ⊆ M → color ⟨B, hB⟩ = q := by
  classical
  induction k generalizing S with
  | zero =>
    refine ⟨S, Set.Subset.rfl, hS, color ⟨∅, rfl⟩, ?_⟩
    intro B hB _
    have hEmpty : B = ∅ := Finset.card_eq_zero.mp hB
    subst B
    rfl
  | succ k ih =>
    let reference : C := color ⟨Finset.range (k + 1), Finset.card_range _⟩
    have existsThinning (T : Set ℕ) (hT : T.Infinite) : Nonempty (RamseyThinning k color T) := by
      have hNonempty : ∃ x : ℕ, x ∈ T := hT.nonempty
      let head := Nat.find hNonempty
      have hHead : head ∈ T := Nat.find_spec hNonempty
      let extend (B : {B : Finset ℕ // B.card = k}) : C :=
        if h : head ∉ B.val then
          color ⟨insert head B.val, (Finset.card_insert_of_notMem h).trans (congrArg (· + 1) B.2)⟩
        else reference
      obtain ⟨V, hVsub, hV, shade, hmono⟩ :=
        ih (T \ Set.Iic head) (hT.sdiff (Set.finite_Iic_nat head)) extend
      refine ⟨⟨head, hHead, V, hVsub, hV, shade, ?_⟩⟩
      intro B hB ha hBV
      simpa only [extend, dite_eq_left ha] using hmono B hB hBV

    let chooseStep (T : {T : Set ℕ // T.Infinite}) : RamseyThinning k color T.val :=
      Classical.choice (existsThinning T.val T.property)
    let states : ℕ → {T : Set ℕ // T.Infinite} :=
      Nat.rec ⟨S, hS⟩ (fun _ T => ⟨(chooseStep T).tail, (chooseStep T).tailInfinite⟩)
    let step (n : ℕ) := chooseStep (states n)
    let tail (n : ℕ) : Set ℕ := (states n).val
    let heads (n : ℕ) : ℕ := (step n).head
    let shades (n : ℕ) : C := (step n).shade
    have recTail (n : ℕ) : tail (n + 1) = (step n).tail := rfl
    have headMem (n : ℕ) : heads n ∈ tail n := (step n).headMem
    have hTailSub (n : ℕ) : tail (n + 1) ⊆ tail n \ Set.Iic (heads n) := by
      rw [recTail]
      exact (step n).tailSub
    have tailsAntitone : Antitone tail :=
      antitone_nat_of_succ_le (fun n _ hx => (hTailSub n hx).1)
    have headsMono : StrictMono heads :=
      strictMono_nat_of_lt_succ (fun n => not_le.mp (hTailSub n (headMem (n + 1))).2)

    obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber shades
    let fiber : Set ℕ := shades ⁻¹' {q}
    have hFiber : fiber.Infinite := Set.infinite_coe_iff.mp hq
    let M : Set ℕ := heads '' fiber
    refine ⟨M, ?_, hFiber.image headsMono.injective.injOn, q, ?_⟩
    · rintro _ ⟨n, _, rfl⟩
      exact tailsAntitone (Nat.zero_le n) (headMem n)
    · intro B hB hBM
      have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
      let b := B.min' hBne
      have hb : b ∈ B := Finset.min'_mem _ _
      obtain ⟨n, hn, heq⟩ := hBM hb
      have hHeadB : heads n ∈ B := heq.symm ▸ hb
      let rest := B.erase (heads n)
      have hRestCard : rest.card = k := by
        rw [Finset.card_erase_of_mem hHeadB, hB]
        omega
      have hRestHead : heads n ∉ rest := Finset.notMem_erase _ _
      have hRestTail : (↑rest : Set ℕ) ⊆ (step n).tail := by
        intro x hx
        obtain ⟨hxne, hxB⟩ := Finset.mem_erase.mp hx
        obtain ⟨j, _, hj⟩ := hBM hxB
        have hbx : b < x := lt_of_le_of_ne (Finset.min'_le B _ hxB) (heq ▸ hxne.symm)
        have hnj : n < j := headsMono.lt_iff_lt.mp (by rwa [heq, hj])
        rw [← recTail]
        exact hj ▸ tailsAntitone (Nat.succ_le_of_lt hnj) (headMem j)
      have hValue := (step n).stable rest hRestCard hRestHead hRestTail
      have hRestore : insert (step n).head rest = B := Finset.insert_erase hHeadB
      have hShade : (step n).shade = q := hn
      have hArg :
          (⟨insert (step n).head rest, (congrArg Finset.card hRestore).trans hB⟩ : {B : Finset ℕ // B.card = k + 1}) = ⟨B, hB⟩ :=
        Subtype.ext hRestore
      rw [hArg, hShade] at hValue
      exact hValue

/-- Local form: the colour map need only be defined on the k-sets of the given infinite set. -/
theorem infiniteRamseyOn {C : Type u} [Finite C] (k : ℕ) (S : Set ℕ) (hS : S.Infinite)
    (color : {B : Finset ℕ // B.card = k ∧ (↑B : Set ℕ) ⊆ S} → C) :
    ∃ (M : Set ℕ) (hMS : M ⊆ S), M.Infinite ∧ ∃ q : C,
      ∀ (B : Finset ℕ) (hB : B.card = k) (hBM : (↑B : Set ℕ) ⊆ M),
        color ⟨B, hB, hBM.trans hMS⟩ = q := by
  classical
  obtain ⟨B₀, hB₀S, hB₀k⟩ := hS.exists_subset_card_eq k
  let extend (B : {B : Finset ℕ // B.card = k}) : C :=
    if h : (↑B.val : Set ℕ) ⊆ S then color ⟨B.val, B.property, h⟩
    else color ⟨B₀, hB₀k, hB₀S⟩
  obtain ⟨M, hMS, hM, q, hmono⟩ := infiniteRamsey k S hS extend
  refine ⟨M, hMS, hM, q, ?_⟩
  intro B hB hBM
  simpa only [extend, dite_eq_left (hBM.trans hMS)] using hmono B hB hBM

end OrdinalGraphEmbeddings
