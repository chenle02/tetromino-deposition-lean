/-
Le Chen. The conditional lower median and independent strip replacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMedianLevels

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

def lowerHalf (P : Measure Ω) (X : Ω → ℝ) := sInf (halfLevels P X)

lemma lowerHalf_spec (P : Measure Ω) [IsProbabilityMeasure P] (hx : Measurable X) :
    isMedian P X (lowerHalf P X) ∧
    ∀ r : ℝ, lowerHalf P X ≤ r ↔ 1/2 ≤ P.real {ω | X ω ≤ r} := by
  obtain ⟨hn,hb⟩ := halfLevels_bounds (P:=P) hx
  let b := lowerHalf P X
  have he : ∀ t, 1/2 ≤ P.real {ω | X ω ≤ t} → b ≤ t :=
    fun _ ht => csInf_le hb ht
  have hl : 1/2 ≤ P.real {ω | b ≤ X ω} :=
    half_limit X b fun t ht => le_of_not_ge fun h => ht.not_ge (he t h)
  have hr : 1/2 ≤ P.real {ω | X ω ≤ b} := by
    have hu := half_limit (P:=P) (fun ω => -X ω) (-b) ?_
    · simpa only [neg_le_neg_iff] using hu
    intro t ht
    obtain ⟨r,hr,hrt⟩ := exists_lt_of_csInf_lt hn (show sInf (halfLevels P X) < -t by
      change b < -t
      linarith)
    refine (measureReal_mono (show {ω | -X ω ≤ t} ⊆ {ω | r < X ω} from ?_)).trans ?_
    · intro ω hw
      exact hrt.trans_le (neg_le.mp (show -X ω ≤ t from hw))
    rw [median_complement hx.aemeasurable]
    change 1/2 ≤ P.real {ω | X ω ≤ r} at hr
    linarith
  refine ⟨⟨hr,hl⟩,fun r => ⟨fun h => hr.trans (measureReal_mono ?_),he r⟩⟩
  exact fun ω hw => (show X ω ≤ b from hw).trans h

end Chord

end TetrominoDeposition.Cell
