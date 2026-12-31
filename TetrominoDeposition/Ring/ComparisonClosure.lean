/-
Le Chen. The two median inequalities, comparison at every centre and the variance consequence.
Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.CompareMean
public import TetrominoDeposition.Ring.SplittingClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

lemma square_center {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hy : MemLp Y 2 P) (b : ℝ) :
    (∫ ω, (Y ω - b)^2 ∂P) = variance Y P + ((∫ ω, Y ω ∂P) - b)^2 := by
  have ht : MemLp (fun ω => Y ω - b) 2 P := hy.sub (memLp_const b)
  have he := variance_eq_sub ht
  rw [variance_sub_const hy.aestronglyMeasurable] at he
  change variance Y P = (∫ ω, (Y ω - b)^2 ∂P) - (∫ ω, Y ω - b ∂P)^2 at he
  rw [integral_sub (hy.integrable one_le_two) (integrable_const _),integral_const,
    probReal_univ,one_smul] at he
  exact (eq_sub_iff_add_eq.mp he).symm

theorem countComparison.{u} : CountComparison.{u} := by
  intro n S _ P _ N hn
  obtain ⟨hp,hq⟩ := count_median hn
  refine ⟨hp,hq,?_⟩
  intro X hi hm Y Z hy hz
  have hc : ∀ b : ℝ, (∫ ω, (Y ω - b)^2 ∂P) ≤ 2 * ∫ ω, (Z ω - b)^2 ∂P :=
    compare_center hn hi hm hy hz
  refine ⟨hc,?_⟩
  have he := hc (∫ ω, Z ω ∂P)
  rwa [square_center hy,square_center hz,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at he

end TetrominoDeposition.Ring
