/-
Le Chen. The fourth moment and the two tails about the mean. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.MeanTailPower
public import TetrominoDeposition.Cell.LayerMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace MeanTail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F B : ℝ → ℝ} {X : Ω → ℝ} {L x m b A S q ε : ℝ}

lemma fourth (hi : Integrable X P) (hL : 0 < L)
    (ht : ∀ x : ℝ, L ≤ x → P.real {ω | x < |X ω - b|} ≤ (L/x)^8) :
    Integrable (fun ω => (X ω-b)^4) P ∧
    (∫ ω, (X ω-b)^4 ∂P) ≤ 2*L^4 := by
  have hm : AEMeasurable (fun ω => (X ω-b)^4) P :=
    (hi.aemeasurable.sub aemeasurable_const).pow_const 4
  rw [← mul_one (2:ℝ)]
  refine layer_moment hm (fun ω => by positivity) probReal_univ.le (by positivity) ?_
  intro t ht'
  have hp : 0 < t := (by positivity : 0 < L^4).trans ht'
  let x := Real.sqrt (Real.sqrt t)
  have hx : 0 < x := by unfold x; positivity
  have he : x^4 = t := by
    rw [show x^4 = (x^2)^2 by ring]
    exact (congrArg (· ^ 2) (Real.sq_sqrt (Real.sqrt_nonneg t))).trans (Real.sq_sqrt hp.le)
  have hl : L ≤ x := by
    by_contra! h
    exact ht'.not_ge (he ▸ (show x^4 ≤ L^4 by gcongr) : t ≤ L^4)
  have hu : {ω | t < (X ω-b)^4} ⊆ {ω | x < |X ω-b|} := by
    intro ω h
    change t < (X ω-b)^4 at h
    change x < |X ω-b|
    by_contra! hh
    apply h.not_ge
    calc
      _ = |X ω-b|^4 := (Even.pow_abs (by decide : Even 4) _).symm
      _ ≤ x^4 := by gcongr
      _ = t := he
  refine ((measureReal_mono hu).trans (ht x hl)).trans_eq ?_
  rw [Real.rpow_neg hp.le,Real.rpow_two,← he]
  ring

end MeanTail

end TetrominoDeposition.Cell
