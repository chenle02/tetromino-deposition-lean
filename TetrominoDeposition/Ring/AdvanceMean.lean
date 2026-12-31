/-
Le Chen. The chance of advancing the carried maximum at the next launch. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.Progress
public import TetrominoDeposition.Ring.WordAverage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℕ → Letter L}

def unfinished (z : ZMod L) (w : List (Letter L)) : ℝ :=
  if progress z w < L-1 then 1 else 0

lemma progress_chance (μ : Measure Mark) (z : ZMod L) :
    (letterLaw L μ).real ({z} ×ˢ {g | Cell.interacting g}) =
      interactionMass μ / (L : ℝ) := by
  rw [letterLaw,measureReal_prod_prod,measureReal_def,uniformOn_univ,
    Measure.count_singleton,ZMod.card,ENNReal.toReal_div,
    ENNReal.toReal_one,ENNReal.toReal_natCast,interactionMass]
  ring

lemma advance_mean (μ : Measure Mark) [IsProbabilityMeasure μ]
    (z : ZMod L) (w : List (Letter L)) :
    (∫ a, (progress z (w ++ [a]) : ℝ) ∂letterLaw L μ) =
      (progress z w : ℝ) + interactionMass μ / L * unfinished z w := by
  classical
  let i := progress z w
  let D : Set (Letter L) := {z - ((i+1 : ℕ) : ZMod L)} ×ˢ {g | Cell.interacting g}
  have he : (fun a => (progress z (w ++ [a]) : ℝ)) =
      fun a => (i : ℝ) + D.indicator (fun _ => unfinished z w) a := by
    funext a
    rw [progress_snoc,advance,Set.indicator]
    by_cases hb : i < L-1
    · by_cases ha : a ∈ D
      · have hx : attempt z (progress z w) a := ⟨hb,ha⟩
        simp [hx,ha,unfinished,show progress z w < L-1 from hb,i]
      · have hx : ¬attempt z (progress z w) a := fun h => ha h.2
        rw [ite_eq_right hx,ite_eq_right ha,add_zero]
    · have hx : ¬attempt z (progress z w) a := fun h => hb h.1
      simp [hx,unfinished,show ¬progress z w < L-1 from hb,i]
  have md := (Set.to_countable D).measurableSet
  rw [he,integral_add (integrable_const _) ((integrable_const _).indicator md),
    integral_const,probReal_univ,one_smul,integral_indicator md,setIntegral_const,
    smul_eq_mul,progress_chance]

omit [IsProbabilityMeasure P] in
lemma avg_progress_step (h : IID P (letterLaw L μ) Z) (z : ZMod L) (n : ℕ) :
    avg L μ (n+1) (fun w => (progress z w : ℝ)) =
      avg L μ n (fun w => (progress z w : ℝ)) + interactionMass μ / L *
        avg L μ n (unfinished z) := by
  rw [avg_add h]
  simp_rw [avg_one h,advance_mean]
  unfold avg
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul]

end TetrominoDeposition.Ring
