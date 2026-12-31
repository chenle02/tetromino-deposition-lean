/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.ResidualSite

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma connection_parameters (ha : 0 < a) (hα : 0 < (α:ℝ)) (hc : 0 < c)
    (ha' : leftRate v a < (α:ℝ))
    (hm : ∀ d ∈ Ioc (0:ℝ) 1, leftRate v a+c*d^2 ≤ leftRate v (a+d)) :
    ∃ b V g : ℝ, 0 < b ∧ b < (α:ℝ) ∧ 1 < V ∧ a+1 ≤ V ∧
      v 0 ≤ (((α:ℝ)-b)/2)*(V-1) ∧ 0 < g ∧ leftRate v a + g ≤ b ∧
      ∀ d ∈ Ioc (0:ℝ) 1, leftRate v a+g*d^2 ≤ leftRate v (a+d) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hα ha')
  obtain ⟨hb₁,hb₂⟩ := max_lt_iff.mp hb
  let V := max (a+1) (v 0/(((α:ℝ)-b)/2)+1)
  have hv : a+1 ≤ V := le_max_left _ _
  let g := min c (b-leftRate v a)
  refine ⟨b,V,g,hb₁,hb',by linarith,hv,?_,lt_min hc (sub_pos.mpr hb₂),
    by linarith only [show g ≤ b-leftRate v a from min_le_right _ _],?_⟩
  · rw [mul_comm,← div_le_iff₀ (half_pos (sub_pos.mpr hb'))]
    exact le_sub_iff_add_le.mpr (le_max_right _ _)
  intro d hd
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg d))
    _).trans (hm d hd)

end Chord

end TetrominoDeposition.Cell
