/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.LocalTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A K : Finset ℤ} {i j : ℤ} {p : Tag} {u t r θ : ℝ}

def sampleProfile (u t : ℝ) (X : ScoreField) (i : ℤ) :=
  (X i (initialWindow t.toNNReal) .output u).1

lemma sampleProfile_meas (u t : ℝ) : Measurable (sampleProfile u t) :=
  measurable_pi_iff.mpr fun i => (observe_meas _ _ _ i).fst

lemma profile_ae (h : MarkedClocks α P N B) (u t : ℝ) :
    AEMeasurable (scoreProfile N B u t) P :=
  (sampleProfile_meas u t).comp_aemeasurable (score_field_law (cell_inputs h) 0).aemeasurable_snd

lemma profile_nonneg (h : MarkedClocks α P N B) :
    ∀ᵐ ω ∂P, ∀ u t, 0 ≤ scoreProfile N B u t ω := by
  filter_upwards [search_event h.1] with ω hw
  exact fun u t i => lineScore_nonneg hw.1 hw.2

lemma profile_increases (h : MarkedClocks α P N B) :
    ∀ᵐ ω ∂P, ∀ u, Monotone (fun t => scoreProfile N B u t ω) := by
  filter_upwards [search_event h.1] with ω hw
  exact fun u _ _ hst i =>
    score_time_mono hw.1 hw.2 _ .output i u (Real.toNNReal_mono hst)

def readControl (N : Ω → Counts) (B : Ω → Bits) (A : Finset ℤ) (u T C c : ℝ)
    (ω : Ω) : ℝ :=
  ∑ i ∈ A, C * Real.exp (c * scoreProfile N B u T ω i)

lemma control_int (h : MarkedClocks α P N B) (A : Finset ℤ) (u T C c : ℝ) :
    Integrable (readControl N B A u T C c) P := by
  unfold readControl
  exact integrable_finsetSum _ fun i _ =>
    (score_exp_int (cell_inputs h) .output u i T.toNNReal c).const_mul C

lemma control_le (A : Finset ℤ) {C c : ℝ} (hc : 0 ≤ C) (h' : 0 ≤ c)
    {f g : Profile ℝ} (he : f ≤ g) (hi : i ∈ A) :
    C * Real.exp (c * f i) ≤ ∑ j ∈ A, C * Real.exp (c * g j) :=
  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (he i) h')) hc).trans
    (Finset.single_le_sum (f:=fun j => C * Real.exp (c * g j)) (fun _ _ => by positivity) hi)

end TetrominoDeposition.Cell
