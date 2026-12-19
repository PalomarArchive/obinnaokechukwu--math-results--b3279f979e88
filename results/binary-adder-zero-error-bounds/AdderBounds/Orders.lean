module

public import AdderBounds.Pattern

@[expose] public section

/-! # Prefix and suffix entropies after permutation -/

noncomputable section
open Real Finset
namespace AdderBounds.Residual
open Spin
variable {n : ℕ} (P Q : Law (Bits n)) (σ : Equiv.Perm (Fin n))
def earlier (i : Fin n) := univ.filter (fun j => j < i)
def later (i : Fin n) := univ.filter (fun j => i < j)
def reindex (P : Law (Bits n)) (σ : Equiv.Perm (Fin n)) := P.push (fun x => x ∘ σ)

private theorem ordered {J : Type} [LinearOrder J] [Fintype J] (R : Law (J → Letter))
    (W : WordLaw J Letter) (he : W.mass = R.p) (i : J) (F : (J → Letter) → (J → Letter))
    (hf : ∀ {z x}, F z = F x ↔ ∀ j ∈ WordLaw.before i, z j = x j)
    {x : J → Letter} (hx : R.p x ≠ 0) (a : Letter) :
    W.cond (Law.flat _ _) i x a = ((R.given F x).push (fun z => z i)).p a := by
  have base : W.cylinder (WordLaw.before i) x = (R.push F).p (F x) := by
    unfold WordLaw.cylinder Law.push
    refine sum_congr rfl fun z _ => ?_
    by_cases h : F z = F x
    · rw [ite_eq_left (hf.mp h),ite_eq_left h,he]
    · rw [ite_eq_right (mt hf.mpr h),ite_eq_right h]
  have joint : W.cylinder (insert i (WordLaw.before i)) (Function.update x i a) =
      (R.push (fun z => (F z,z i))).p (F x,a) := by
    unfold WordLaw.cylinder Law.push
    refine sum_congr rfl fun z _ => ?_
    rw [he]
    suffices hh : (∀ j ∈ insert i (WordLaw.before i), z j = Function.update x i a j) ↔ (F z,z i) = (F x,a) by
      by_cases h : (F z,z i) = (F x,a)
      · rw [ite_eq_left (hh.mpr h),ite_eq_left h]
      · rw [ite_eq_right (mt hh.mp h),ite_eq_right h]
    rw [forall_mem_insert,Function.update_self,Prod.mk.injEq,hf,and_comm]
    refine and_congr_left fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
    rw [Function.update_of_ne (ne_of_lt (mem_filter.mp hj).2)]
  rw [WordLaw.cond,base,ite_eq_right (R.mass_of_point F hx),joint,Law.given_push _ _ _ hx]

theorem first_step (i : Fin n) : P.mean (fun x => (P.front i x).entropy) =
    step P (earlier i) i := by
  rw [step_avg]
  apply P.congr
  intro x hx
  apply congrArg Law.entropy
  exact Law.ext (ordered P P.forward rfl i (mask (earlier i)) (mask_eq _) hx)

theorem last_step (i : Fin n) : P.mean (fun x => (P.back i x).entropy) =
    step P (later i) i := by
  rw [step_avg]
  apply P.congr
  intro x hx
  apply congrArg Law.entropy
  exact Law.ext (ordered (J:=(Fin n)ᵒᵈ) P P.reverse rfl i (mask (later i)) (mask_eq _) hx)

private theorem inj : Function.Injective (fun (x : Bits n) => x ∘ σ) := by
  intro x y h; funext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact congrFun h j

theorem reindex_entropy : (reindex P σ).entropy = P.entropy := P.inj_entropy (inj σ)

theorem reindex_rem (S : Finset (Fin n)) : rem (reindex P σ) S = rem P (S.image σ) := by
  have eq : (fun x : Bits n => mask S (x ∘ σ)) = (fun x => (mask (S.image σ) x) ∘ σ) := by
    funext x j
    simp [mask,σ.injective.eq_iff]
  rw [rem,rem,reindex_entropy,reindex,Law.push_comp,eq,← Law.push_comp (F:=mask (S.image σ))
    (G:=fun x => x ∘ σ),Law.inj_entropy _ (inj σ)]

theorem reindex_step (S : Finset (Fin n)) (i : Fin n) :
    step (reindex P σ) S i = step P (S.image σ) (σ i) := by
  rw [step,step,reindex_rem,reindex_rem,image_insert]

theorem reindex_inj (hi : Set.InjOn (letterMap plus) (P.support Q)) :
    Set.InjOn (letterMap plus) ((reindex P σ).support (reindex Q σ)) := by
  have pre (D : Law (Bits n)) (x : Bits n) (hx : (reindex D σ).p x ≠ 0) :
      ∃ z : Bits n, z ∘ σ=x ∧ D.p z ≠ 0 := by
    obtain ⟨z,rfl⟩ := D.push_pos _ hx
    refine ⟨z,rfl,?_⟩
    have e : (reindex D σ).p (z ∘ σ) = D.p z := by
      unfold reindex Law.push
      dsimp
      rw [sum_eq_single z]
      · simp
      · intro y _ hy; simp [show y ∘ σ ≠ z ∘ σ from (inj σ).ne hy]
      · simp
    rwa [e] at hx
  rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨x',y'⟩ ⟨hx',hy'⟩ h
  obtain ⟨a,rfl,ha⟩ := pre P x hx
  obtain ⟨b,rfl,hb⟩ := pre Q y hy
  obtain ⟨c,rfl,hc⟩ := pre P x' hx'
  obtain ⟨d,rfl,hd⟩ := pre Q y' hy'
  have e : letterMap plus (a,b) = letterMap plus (c,d) := by
    funext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact congrFun h j
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (@hi (a,b) ⟨ha,hb⟩ (c,d) ⟨hc,hd⟩ e)
  rfl
end AdderBounds.Residual
