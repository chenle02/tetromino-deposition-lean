/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.CeilingBlock

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v η δ θ : ℝ} {b T : ℕ}

lemma upper_real (h : Inputs μ P N B) {a r d : ℝ} {t₀ : Time}
    (ha : 0 ≤ a) (hr : a < r) (ht₀ : 0 < t₀) (hd : 0 < d)
    (he : ∀ (m : ℕ) (z : ℤ),
      P.real {ω | (m : ℝ)*(a*t₀) < scoreFromZero N B side u z (m*t₀) ω} ≤
        Real.exp (-d*m)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z (t : Time), 1 ≤ t →
      P.real {ω | r < scoreFromZero N B side u z t ω / (t : ℝ)} ≤
        C * Real.exp (-c * (t : ℝ)) := by
  let A := a * (t₀ : ℝ) / (r-a)
  let c := d / (t₀ : ℝ)
  have hc : 0 < c := div_pos hd ht₀
  refine ⟨max 1 (Real.exp (c*A)),c,zero_lt_one.trans_le (le_max_left _ _),hc,?_⟩
  intro z t ht
  have hp : (0 : ℝ) < t := show (0:Time) < t from zero_lt_one.trans_le ht
  rcases le_total A (t : ℝ) with hA|hA
  · refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
    refine le_trans ?_ ((he (wholeBlocks t t₀+1) z).trans (next_decay t ht₀ hd))
    apply real_event_le
    filter_upwards [fromZero_mono h side u z] with ω hω
    intro e
    exact (next_threshold ht₀ ha hr hA).trans_lt
      (((lt_div_iff₀ hp).mp e).trans_le (hω (next_fits t ht₀)))
  · exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ |>.trans ((early_time c A t hc hA).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

variable [IsProbabilityMeasure μ]

lemma upper_deviation (h : Inputs μ P N B) (hμ : 0 < μ {g | interacting g})
    (side : EndFixed) (u ε : ℝ) (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z (t : Time), 1 ≤ t →
      P.real {ω | lineSpeed P N B side u + ε < scoreFromZero N B side u z t ω / (t : ℝ)} ≤
        C * Real.exp (-c * (t : ℝ)) := by
  obtain ⟨T,hT,d,hd,he⟩ := upper_multiple h hμ side u (show 0 < ε/4 by positivity)
  exact upper_real h (by linarith [(speed_bounds h side u).1]) (by linarith) hT hd he

end TetrominoDeposition.Cell
