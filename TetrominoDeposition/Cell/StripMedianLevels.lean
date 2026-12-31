/-
Le Chen. The conditional lower median and independent strip replacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMedianTarget
public import TetrominoDeposition.Cell.MedianHalves

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {m a B : ℝ}

/-- The set of levels with cumulative mass at least one half. -/
def halfLevels (P : Measure Ω) (X : Ω → ℝ) :=
  {r : ℝ | 1/2 ≤ P.real {ω | X ω ≤ r}}

lemma median_cutoff (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) :
    ∃ c : ℝ, 1/2 < P.real {ω | |X ω| ≤ c} := by
  let A := fun n : ℕ => {ω | |X ω| ≤ (n:ℝ)}
  have hm : Monotone A := by
    intro i j hij ω hw
    exact le_trans (show |X ω| ≤ (i:ℝ) from hw) (Nat.cast_le.mpr hij)
  have hu : ⋃ n, A n = univ := by
    exact eq_univ_of_forall fun ω => mem_iUnion.mpr (exists_nat_ge |X ω|)
  have ht : Tendsto (fun n => P.real (A n)) atTop (𝓝 (P.real (⋃ n, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop (μ:=P) hm)
  rw [hu,probReal_univ] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).exists
  exact ⟨n,hn⟩

lemma halfLevels_bounds (hx : Measurable X) :
    (halfLevels P X).Nonempty ∧ BddBelow (halfLevels P X) := by
  obtain ⟨c,hc⟩ := median_cutoff P X
  refine ⟨⟨c,hc.le.trans (measureReal_mono fun ω hw =>
    (le_abs_self (X ω)).trans hw)⟩, -c,fun r hr => ?_⟩
  by_contra! h
  have hd : 1/2 < P.real {ω | r < X ω} :=
    hc.trans_le (measureReal_mono fun ω hw =>
      h.trans_le (abs_le.mp (show |X ω| ≤ c from hw)).1)
  rw [median_complement hx.aemeasurable] at hd
  exact (show P.real {ω | X ω ≤ r} < 1/2 by linarith).not_ge hr

end Chord

end TetrominoDeposition.Cell
