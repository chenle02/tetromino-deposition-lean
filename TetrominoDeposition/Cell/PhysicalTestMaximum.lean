/-
Le Chen. Three tests at zero slope in physical units. Book, Chapters 14, 15 and 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalTestScores

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Ages Shells.Variables

namespace PhysicalTest

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (X : Diagram Ω)

def peak (t : Time) (b : ℝ) (ω : Ω) :=
  sSup ((fun i : ℤ => max (S X 0 i t ω - (t:ℝ)*speedV X 0) 0) ''
    {i : ℤ | |(i:ℝ)| ≤ b})

lemma scale_sup (f : ℤ → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    sSup ((fun i => X.d * f i) '' {i : ℤ | |(i:ℝ)| ≤ b}) =
      X.d * sSup (f '' {i : ℤ | |(i:ℝ)| ≤ b}) := by
  let J := {i : ℤ | |(i:ℝ)| ≤ b}
  have hf : J.Finite := by
    refine (finite_Icc (-⌈b⌉) ⌈b⌉).subset ?_
    intro i hi
    have hh := abs_le.mp ((show |(i:ℝ)| ≤ b from hi).trans (Int.le_ceil b))
    exact ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩
  have hne : J.Nonempty := ⟨0, by simpa [J] using hb⟩
  have hg := (hne.image f).isGreatest_csSup (hf.image f)
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨i,hi,he⟩ := hg.1
    exact ⟨i,hi,congrArg (X.d * ·) he⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact mul_le_mul_of_nonneg_left (hg.2 ⟨i,hi,rfl⟩) X.d_pos.le

lemma rise_id (t : Time) {b : ℝ} (hb : 0 ≤ b) (ω : Ω) :
    X.rise 0 (duration X t) b ω = X.d * peak X t b ω := by
  unfold Diagram.rise peak
  rw [← scale_sup X _ hb]
  simp only [flat, mul_max_of_nonneg _ _ X.d_pos.le, mul_zero]

end PhysicalTest

end TetrominoDeposition.Cell
