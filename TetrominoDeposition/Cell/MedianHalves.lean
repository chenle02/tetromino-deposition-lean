/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.ScoreEnvelopeTarget
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {q π p t k r a b S C x y : ℝ}

lemma half_limit (X : Ω → ℝ) (b : ℝ)
    (h : ∀ x < b, P.real {ω | X ω ≤ x} ≤ 1/2) :
    1/2 ≤ P.real {ω | b ≤ X ω} := by
  let S := fun n : ℕ => {ω | X ω ≤ b-1/((n:ℝ)+1)}
  have hm : Monotone S := by
    intro i j hij ω hw
    have hd : 1/((j:ℝ)+1) ≤ 1/((i:ℝ)+1) := by gcongr
    exact le_trans hw (by linarith : b-1/((i:ℝ)+1) ≤ b-1/((j:ℝ)+1))
  have ht : Tendsto (fun n => P.real (S n)) atTop (𝓝 (P.real (⋃ n, S n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop (μ:=P) hm)
  have hb : P.real (⋃ n, S n) ≤ 1/2 :=
    le_of_tendsto' ht fun _ => h _ (sub_lt_self _ (by positivity))
  have hu : univ ⊆ (⋃ n, S n) ∪ {ω | b ≤ X ω} := by
    intro ω _
    rcases le_or_gt b (X ω) with he|he
    · exact .inr he
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜:=ℝ) |>.eventually (gt_mem_nhds (sub_pos.mpr he))).exists
    exact .inl (mem_iUnion.mpr ⟨n,by
      change X ω ≤ b-1/((n:ℝ)+1)
      change 1/((n:ℝ)+1) < b-X ω at hn
      linarith⟩)
  have he := (measureReal_mono (μ:=P) hu).trans (measureReal_union_le _ _)
  rw [probReal_univ] at he
  linarith

lemma median_complement (hx : AEMeasurable X P) (b : ℝ) :
    P.real {ω | b < X ω} = 1-P.real {ω | X ω ≤ b} := by
  have h : NullMeasurableSet {ω | X ω ≤ b} P := hx.nullMeasurable measurableSet_Iic
  rw [← probReal_univ (μ:=P),← measureReal_compl₀ h]
  congr 1
  ext
  simp

end Chord

end TetrominoDeposition.Cell
