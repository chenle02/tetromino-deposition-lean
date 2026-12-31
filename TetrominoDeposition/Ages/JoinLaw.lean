/-
Le Chen. A lower bound from two independent winning scores. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.JoinPair

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

lemma score_exceed_eq (X : Diagram Ω) (h : LineInput.{v}) (a p w : ℝ) (i : ℤ) (s : ℝ) :
    X.law {ω | s < X.score a p w i ω} = X.law {ω | s < X.score 0 p w 0 ω} :=
  (X.score_law h a p w i).measure_mem_eq (measurableSet_Ioi (a := s))

lemma score_join_prob (h : LineInput.{v}) (hk : X.KernelInput)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (w s t : ℝ) :
    X.law.real {ω | s < X.score 0 p w 0 ω} * X.law.real {ω | t < X.score 0 q w 0 ω} ≤
    X.law.real {ω | s+t < X.score 0 (p+q) w 0 ω} := by
  let Z := X.joinPair (0+p) q w
  let S := X.score 0 p w
  obtain ⟨hz,hi⟩ := X.joinPair_indep h le_rfl hp q w
  have he : X.law.real {ω | t < (Z ω).1} = X.law.real {ω | t < X.score 0 q w 0 ω} :=
    congrArg ENNReal.toReal (X.score_exceed_eq h (0+p) q w 0 t)
  have hsel := picked_intersection (S := S) (Z := Z) hz
    (fun i => (X.score_law h 0 p w i).aemeasurable_fst) hi s t
    (fun i => X.score_exceed_eq h 0 p w i s)
  rw [he] at hsel
  refine hsel.ge.trans ?_
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω
  rintro ⟨hs,ht⟩
  exact (add_lt_add hs ht).trans_le
    ((joinPair_wins hω.1 hω.2 (0+p) q w).prepend hω.1 hω.2 le_rfl hp hq)

end Diagram

end TetrominoDeposition.Ages
