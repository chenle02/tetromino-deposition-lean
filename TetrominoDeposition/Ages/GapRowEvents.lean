/-
Le Chen. Deviations and dyadic levels along the chosen record sequence. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapSlopeTimePoint

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

def high (n : ℕ) (A ε : ℝ) : Set (Profile ℝ) :=
  {P | ∃ i : ℤ, |(i:ℝ)| ≤ A*Y.W n ∧ ε*Y.B n < Y.dev n P i}

lemma S_measurable (n : ℕ) : Measurable (Y.S n) :=
  (measurable_pi_apply _).div_const _

lemma high_measurable (n : ℕ) (A ε : ℝ) : MeasurableSet (Y.high n A ε) := by
  simp only [high,ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (Y.dev_measurable n i))

def after (X : Diagram Ω) (t : ℝ) (z : Profile ℝ × Ω) := repin (X.evolve t z.1 z.2)

lemma point_small (hA : 1 ≤ A) (he : 0 < ε) (hd : 0 < δ) (G : X.GapSetup ν cap) :
    ∀ᶠ n in atTop, ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      ν.real {P | ε*Y.B n < |Y.dev n P i|} ≤ δ := by
  have hν := G.limit.1
  filter_upwards [Y.point A hA (min ε δ) (lt_min he hd)] with n hn
  intro i hi
  refine le_trans ?_ ((hn i hi).trans (min_le_right _ _))
  exact measureReal_mono fun _ hx => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (min_le_left ε δ) (G.B_pos (Y.one n)).le) hx

include G in
lemma level_large (J : ℕ) : ∀ᶠ n in atTop, J ≤ Y.level n := by
  filter_upwards [(Y.W_grow G).eventually (eventually_ge_atTop (2*2^J))] with n hn
  have ht := lt_of_le_of_lt hn (Y.upper n)
  exact le_of_not_gt fun h => ht.not_ge
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two h.le) zero_le_two)

end GapRow

end Diagram

end TetrominoDeposition.Ages
