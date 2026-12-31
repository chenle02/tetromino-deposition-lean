/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.IntervalPower

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v η δ θ : ℝ} {b T : ℕ}

variable [IsProbabilityMeasure μ]

lemma upper_multiple (h : Inputs μ P N B) (hμ : 0 < μ {g | interacting g})
    (side : EndFixed) (u : ℝ) (hη : 0 < η) :
    let a := lineSpeed P N B side u + 3*η
    ∃ T : Time, 0 < T ∧ ∃ d : ℝ, 0 < d ∧ ∀ (m : ℕ) (z : ℤ),
      P.real {ω | (m : ℝ)*(a*T) < scoreFromZero N B side u z (m*T) ω} ≤
        Real.exp (-d*m) := by
  let v := lineSpeed P N B side u
  let a := v + 3*η
  obtain ⟨δ,θ,_,_,hθ,hg⟩ := weighted_block h hμ side u hη
  obtain ⟨T,ht,hb,_,hi,he⟩ := hg.exists
  refine ⟨T,by positivity,θ*η,by positivity,?_⟩
  intro m z
  have eq := (same_score h side u (m*T) z).measure_mem_eq
    (measurableSet_Ioi (a := (m:ℝ)*(a*T)))
  have e : P.real {ω | (m : ℝ)*(a*T) < scoreFromZero N B side u z (m*T) ω} =
      P.real {ω | (m : ℝ)*(a*T) < scoreFromZero N B side u 0 (m*T) ω} :=
    congrArg ENNReal.toReal eq
  simp only [NNReal.coe_natCast]
  rw [e]
  have hl := (upper_exp_event h hθ hb ht side u m a).trans
    (interval_power h hθ hb hi _ he.le m)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (θ*a*m))
  rw [←Real.exp_add]
  refine hl.trans_eq (congrArg Real.exp ?_)
  unfold a v
  ring

end TetrominoDeposition.Cell
