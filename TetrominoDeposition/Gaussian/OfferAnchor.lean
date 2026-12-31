/-
Le Chen. Moving the reference site and adjoining an offer there. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.StepClosure
public import TetrominoDeposition.Gaussian.BlockTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {I : Finset ℤ} {s : ℝ}

/-- Combine the new offer at zero with an existing one if necessary. -/
lemma anchor_offer (hI : I.Nonempty) (x : ℤ) (hs : 0 < s)
    (f : ℤ → ℝ) (c : ℝ) :
    ∃ g : ℤ → ℝ, ∀ X : Profile ℝ,
      let Y := fun i => X (x+i) - X x
      let J := insert (0 : ℤ) (I.image fun i => i-x)
      offered J (Finset.insert_nonempty _ _) g Y / s =
        max (I.sup' hI fun i => X i / s + f i) (X x / s + c) - X x / s := by
  let u := if x ∈ I then max (f x) c else c
  let g : ℤ → ℝ := fun j => s * (if j = 0 then u else f (x+j))
  refine ⟨g,fun X => ?_⟩
  let Y := fun i => X (x+i) - X x
  let J := insert (0 : ℤ) (I.image fun i => i-x)
  let z := fun i => X i / s + f i
  change offered J _ g Y / s = max (I.sup' hI z) (X x / s + c) - X x / s
  have eq (r : ℝ) : offered J (Finset.insert_nonempty _ _) g Y / s ≤ r ↔
      max (I.sup' hI z) (X x / s + c) - X x / s ≤ r := by
    rw [div_le_iff₀ hs, offered, Finset.sup'_le_iff, sub_le_iff_le_add, max_le_iff,
      Finset.sup'_le_iff]
    have he : Y 0 + g 0 = u * s := by simp [Y,g,mul_comm]
    have hi (i : ℤ) (hx : i ≠ x) :
        Y (i-x) + g (i-x) ≤ r * s ↔ z i ≤ r + X x / s := by
      symm
      rw [← sub_le_iff_le_add, ← mul_le_mul_iff_left₀ hs]
      simp only [Y,g,z,ite_eq_right (sub_ne_zero.mpr hx),show x + (i-x) = i by omega,
        sub_mul,add_mul,div_mul_cancel₀ _ hs.ne']
      ring_nf
    have hc : X x / s + c ≤ r + X x / s ↔ c ≤ r := by rw [add_comm,add_le_add_iff_right]
    rw [hc]
    constructor
    · intro h
      have h0 := h 0 (Finset.mem_insert_self _ _)
      rw [he,mul_le_mul_iff_left₀ hs] at h0
      constructor
      · intro i hmem
        by_cases hx : i = x
        · subst i
          simp only [u, ite_eq_left hmem,max_le_iff] at h0
          unfold z
          linarith only [h0.1]
        exact (hi i hx).mp (h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem)))
      · exact le_trans (by unfold u; split <;> simp) h0
    · rintro ⟨h,hc'⟩ j hj
      by_cases hx : j = 0
      · rw [hx,he,mul_le_mul_iff_left₀ hs]
        unfold u
        split
        · rename_i hmem
          have := h x hmem
          unfold z at this
          exact max_le (by linarith) hc'
        · exact hc'
      obtain ⟨i,hmem,rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hj).resolve_left hx)
      exact (hi i (by omega)).mpr (h i hmem)
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

end TetrominoDeposition.Gaussian
