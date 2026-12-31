/-
Le Chen. Average shifts of a single interval over the original sample space. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Interior.SepCount
public import TetrominoDeposition.Shells.Diameter.TallyBase

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Diameter (Data grid tally_cap tallyCount tallyCount_eq)
open MeasureTheory Filter
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma sep_single (hs : SpatialLaw D.μ) {M : ℕ} {a t y w d W h : ℝ}
    {E A : Set AxisZ} {z : ℤ} (hW : 0 < W) (hh : 1 ≤ h*W)
    (he : Reads (fun X => ¬ Covered M (h*W) (Mid a t y (w+W) d X)) E)
    (ha : Reads (sepHit a t y w d (h*W) z) A) :
    D.μ.real A ≤ M*(9*h) + D.μ.real E := by
  let I := grid W
  let Y (j : ℤ) := shiftAxis j ⁻¹' A
  have hY (j : ℤ) : MeasurableSet (Y j) := (hs j).measurable ha.1
  have heq (j : ℤ) : D.μ.real (Y j) = D.μ.real A :=
    congrArg ENNReal.toReal ((hs j).measure_preimage ha.1.nullMeasurableSet)
  obtain ⟨hi,hv⟩ := D.tally_expect I Y (fun j _ => hY j)
  have hall (ω : Ω) : tallyCount I Y (D.read ω) ≤ (I.card : ℝ) := by
    rw [tallyCount_eq]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have hc : ∀ᵐ ω ∂D.law, D.read ω ∉ E → tallyCount I Y (D.read ω) ≤ M*(9*(h*W)) := by
    filter_upwards [D.support] with ω hω hout
    have hcov := not_not.mp (mt (he.2 _ hω.1).mpr hout)
    rw [tallyCount_eq]
    refine sep_count hh hcov z _ (Finset.filter_subset _ _) ?_
    exact fun j hj => (ha.2 _ (shift_regular hω.1 j)).mp (Finset.mem_filter.mp hj).2
  have hpos := zero_lt_one.trans_le hh
  have hu := tally_cap univ {ω | D.read ω ∈ E} (by positivity) (Nat.cast_nonneg _) hi hall hc
  rw [setIntegral_univ,probReal_univ,mul_one,hv,← D.transport he.1] at hu
  simp only [heq,Finset.sum_const,nsmul_eq_mul] at hu
  have hw : W ≤ (I.card : ℝ) := sep_grid_lower hW
  have hp : 0 < h := pos_of_mul_pos_left hpos hW.le
  apply le_of_mul_le_mul_left _ (hW.trans_le hw)
  linarith only [hu,mul_le_mul_of_nonneg_left hw
    (show 0 ≤ (M:ℝ)*(9*h) by positivity)]

end TetrominoDeposition.Shells.Interior
