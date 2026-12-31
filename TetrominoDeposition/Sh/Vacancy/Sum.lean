/- Le Chen. X1a. Finite matching of the two generators, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Vacancy.Pairing

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

variable {D : Rows} {b : ℝ} {i j z : ℤ} {F H : Scores}

lemma first_quiet (h : i ∉ live (combined D b)) : first D b i = base D b := by
  rw [first,quiet (mt present.mpr h)]

lemma last_quiet (h : i ∉ live (hat D b)) (hd : BoundedRows D) :
    last D b i = base D b := by
  have hh : hat D b i = ⊥ := by_contra fun he => h he
  rw [last,swap hd,Pair.launch_vacant hh]; rfl

lemma boundary_live (hz : boundary D b z) :
    z ∈ live (combined D b) ∧ z+1 ∈ live (combined D b) := by
  obtain ⟨ha,hd⟩ := bound_labels hz
  exact ⟨(fun e => by rw [none_iff.mpr e] at ha; cases ha),
    fun e => by rw [none_iff.mpr e] at hd; cases hd⟩

lemma common_support (h : BoundedRows D) :
    ∃ S : Finset ℤ, ∀ b : ℝ, ∀ j ∉ S,
      last D b j = base D b ∧ first D b j = base D b ∧ gain D j b = 0 := by
  have hf := h.finA.union h.finB
  have hs := hf.union (hf.image (fun x => x - 1))
  refine ⟨hs.toFinset,?_⟩
  intro b j hj
  have ho := mt hs.mem_toFinset.mpr hj
  have ho' : j ∉ live (combined D b) := fun he => ho (.inl (present.mp he))
  refine ⟨last_quiet ?_ h,first_quiet ho',ite_eq_right fun hz => ho' (boundary_live hz).1⟩
  exact fun he => ho (Exchange.PriceIdentity.shiftArr_support_subset
    (F := combined D b) (lab := label D b) (fun _ hx => present.mp hx) he)

lemma paired_sum (h : BoundedRows D) (ho : Sorted D b) :
    generator D b = ∑ j ∈ (h.finite b).toFinset, (last D b (dest D b j) - first D b j) := by
  let S := (h.finite b).toFinset
  have hi : InjOn (dest D b) (S : Set ℤ) := by simpa [S] using landing_inj ho
  have he : ∀ j ∉ S.image (dest D b), last D b j - base D b = 0 := by
    intro j hj
    apply sub_eq_zero.mpr
    apply last_quiet _ h
    rw [← image_live]
    rintro ⟨x,hx,rfl⟩
    exact hj (Finset.mem_image_of_mem _ ((h.finite b).mem_toFinset.mpr hx))
  have he' : ∀ j ∉ S, first D b j - base D b = 0 :=
    fun _ hj => sub_eq_zero.mpr (first_quiet (mt (h.finite b).mem_toFinset.mpr hj))
  rw [generator,tsum_eq_sum he,tsum_eq_sum he',Finset.sum_image hi,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => sub_sub_sub_cancel_right _ _ _

lemma generator_eq (h : BoundedRows D) (ho : Sorted D b) (hp : Paired D b) :
    generator D b = ∑' z, gain D z b := by
  rw [paired_sum h ho]
  have out : ∀ j ∈ (h.finite b).toFinset, ¬boundary D b j → ¬boundary D b (j-1) →
      last D b (dest D b j) - first D b j = 0 := by
    intro j hj hr hl
    rw [last,swap h,hp.1 j ((h.finite b).mem_toFinset.mp hj) hr hl]
    exact sub_self _
  by_cases he : ∃ z, boundary D b z
  · obtain ⟨z,hz⟩ := he
    obtain ⟨ha,hd⟩ := bound_labels hz
    have uniq : ∀ i, boundary D b i → i = z := by
      intro i hi
      obtain ⟨ha',hd'⟩ := bound_labels hi
      have := ho _ _ ha hd'
      have := ho _ _ ha' hd
      omega
    have hs : ({z,z+1} : Finset ℤ) ⊆ (h.finite b).toFinset := by
      intro i hi
      apply (h.finite b).mem_toFinset.mpr
      simp at hi
      rcases hi with rfl|rfl
      · exact (boundary_live hz).1
      · exact (boundary_live hz).2
    rw [tsum_eq_single (f := fun i => gain D i b) z (fun i hi => ite_eq_right (mt (uniq i) hi))]
    rw [← Finset.sum_subset hs (fun i hi hn => out i hi
      (fun e => hn (by simp [uniq i e])) (fun e => by have := uniq _ e; simp at hn; omega))]
    obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp (true_iff.mp ha).2
    obtain ⟨w,hw⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt (bot_le.trans_lt hz.2))
    obtain ⟨_,_,_,_,el,er⟩ := hp.2 z hz u w hu.symm hw.symm
    rw [Finset.sum_insert (by simp),Finset.sum_singleton,dest,ite_eq_left ha,dest,
      ite_eq_right (by simp [hd]),el,er,gain,ite_eq_left hz,← hu,WithBot.unbotD_coe]
    have ew : (D.B (z+1)).unbotD 0 + b = w := by
      cases ev : D.B (z+1) <;> simp [ev,← WithBot.coe_add] at hw
      exact hw.symm
    rw [ew]
  push Not at he
  rw [Finset.sum_eq_zero (fun i hi => out i hi (he _) (he _))]
  simp [gain,he]

end TetrominoDeposition.Sh.Vacancy
