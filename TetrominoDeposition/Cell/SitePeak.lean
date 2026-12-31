/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.WeightedTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

lemma sitePeak_eq {b : ℕ} (hb : 0 < b) (f : ℕ → ℝ) :
    ∃ j < b, sitePeak b f = f j := by
  rw [sitePeak, dite_eq_left hb]
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup'
    (show (Finset.range b).Nonempty from ⟨0,Finset.mem_range.mpr hb⟩) f
  exact ⟨j,Finset.mem_range.mp hj,he⟩

lemma le_sitePeak {b j : ℕ} (hj : j < b) (f : ℕ → ℝ) : f j ≤ sitePeak b f := by
  rw [sitePeak, dite_eq_left (Nat.zero_le j |>.trans_lt hj)]
  exact Finset.le_sup' f (Finset.mem_range.mpr hj)

lemma measurable_sitePeak (b : ℕ) : Measurable (sitePeak b) := by
  by_cases hb : 0 < b
  · let f (j : ℕ) (x : ℕ → ℝ) := x j
    have hm := Finset.measurable_sup'
      (show (Finset.range b).Nonempty from ⟨0,Finset.mem_range.mpr hb⟩)
      (f:=f) (fun j _ => measurable_pi_apply j)
    convert hm using 1
    funext x
    simp only [Finset.sup'_apply,sitePeak,dite_eq_left hb,f]
  · unfold sitePeak
    simp only [dite_eq_right hb]
    exact measurable_const

lemma measurable_natPeak (b : ℕ) :
    Measurable (fun f : ℕ → ℕ => (Finset.range b).sup f) := by
  let g (j : ℕ) (f : ℕ → ℕ) := f j
  have hm : Measurable ((Finset.range b).sup g) :=
    Finset.sup_induction measurable_const (fun _ hi _ hj => hi.sup hj)
      fun j _ => measurable_pi_apply j
  simpa only [show (Finset.range b).sup g = (fun f : ℕ → ℕ => (Finset.range b).sup f)
    by funext f; exact Finset.sup_apply _ _ _] using hm

end TetrominoDeposition.Cell
