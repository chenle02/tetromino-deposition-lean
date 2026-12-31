/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.MedianHalves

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

lemma median_exists (hx : AEMeasurable X P) (hh : P.real {ω | C < |X ω|} < 1/2) :
    ∃ b, isMedian P X b := by
  let F := {x | 1/2 ≤ P.real {ω | X ω ≤ x}}
  have hl : BddBelow F := by
    refine ⟨-C,fun x h => le_of_not_gt fun he => ?_⟩
    refine hh.not_ge (le_trans h (measureReal_mono ?_))
    intro ω hw
    change X ω ≤ x at hw
    change C < |X ω|
    exact (by linarith : C < -(X ω)).trans_le (neg_le_abs _)
  have hC : C ∈ F := by
    have he : P.real {ω | C < X ω} < 1/2 :=
      (measureReal_mono fun ω h => lt_of_lt_of_le h (le_abs_self (X ω))).trans_lt hh
    rw [median_complement hx] at he
    change 1/2 ≤ P.real {ω | X ω ≤ C}
    linarith
  let b := sInf F
  refine ⟨b,?_,half_limit X b ?_⟩
  · have he := half_limit (P:=P) (fun ω => -X ω) (-b) ?_
    · simpa only [neg_le_neg_iff] using he
    intro x hx'
    let t := (b-x)/2
    have h₁ : b < t := by unfold t; linarith
    have h₂ : t < -x := by unfold t; linarith
    have he : 1/2 ≤ P.real {ω | X ω ≤ t} := by
      by_contra! h
      have hg : t ≤ b := le_csInf ⟨C,hC⟩ fun t ht => le_of_not_gt fun hc =>
        h.not_ge (le_trans ht (measureReal_mono fun _ hw => le_trans hw hc.le))
      linarith
    have hm : P.real {ω | x < -X ω} ≥ 1/2 := by
      refine he.trans (measureReal_mono ?_)
      intro ω hw
      change X ω ≤ t at hw
      change x < -X ω
      linarith
    rw [median_complement (X:=fun ω => -X ω) hx.neg] at hm
    linarith
  intro x ht
  exact le_of_not_gt fun h => ht.not_ge (csInf_le hl (show x ∈ F from h.le))

lemma median_near (hh : P.real {ω | C < |X ω|} < 1/2) (hb : isMedian P X b) :
    |b| ≤ C := by
  refine abs_le.mpr ⟨le_of_not_gt fun h => ?_,le_of_not_gt fun h => ?_⟩
  · exact hh.not_ge (hb.1.trans (measureReal_mono fun ω (hw : X ω ≤ b) =>
      lt_of_lt_of_le (by linarith) (neg_le_abs (X ω))))
  exact hh.not_ge (hb.2.trans (measureReal_mono fun ω (hw : b ≤ X ω) =>
    lt_of_lt_of_le h (hw.trans (le_abs_self (X ω)))))

end Chord

end TetrominoDeposition.Cell
