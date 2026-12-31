/-
Le Chen. Lower limit and mean convergence at a fixed launch count. Book, Chapter 4.
-/
module

public import TetrominoDeposition.Ring.MeanLimit
public import TetrominoDeposition.Ring.Peak
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {Z : Ω → ℕ → Letter L}

omit [IsProbabilityMeasure P] in
/-- A countable sequence of strict lower thresholds suffices. -/
lemma all_lower {Y : ℕ → Ω → ℝ} {v : ℝ}
    (h : ∀ b : ℝ, b < v → ∀ᵐ ω ∂P, ∀ᶠ n in atTop, b < Y n ω) :
    ∀ᵐ ω ∂P, ∀ b : ℝ, b < v → ∀ᶠ n in atTop, b < Y n ω := by
  have hg (m : ℕ) := h (v - 1 / ((m : ℝ) + 1)) (sub_lt_self _ (by positivity))
  filter_upwards [ae_all_iff.mpr hg] with ω hw b hb
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
  exact (hw m).mono fun n hn => lt_trans (by linarith) hn

lemma count_lower (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (x : ZMod L) :
    ∀ᵐ ω ∂P, ∀ b : ℝ, b < launchSpeed L μ →
      ∀ᶠ n : ℕ in atTop, b < height (Z ω) n x / n := by
  refine all_lower (Y := fun n ω => height (Z ω) n x / n) ?_
  intro b hb
  obtain ⟨T,ht,hb'⟩ := (unit_speed ha h).2.2 b hb x
  exact eventual_above (X := fun n ω => height (Z ω) n x)
    (fun n => prefix_integrable h n (fun p => p x))
    (fun n θ => prefix_integrable h n (fun p => Real.exp (θ * p x)))
    (column_submul ha h x) ht hb'

lemma ratio_mean_le {m a v : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v) (hb : a ≤ v * m) :
    a / m ≤ v := by
  rcases hm.eq_or_lt with rfl|hm
  · rwa [div_zero]
  · exact (div_le_iff₀ hm).mpr hb

lemma count_l1 (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (x : ZMod L) :
    Tendsto (fun n : ℕ => ∫ ω, |height (Z ω) n x / n - launchSpeed L μ| ∂P)
      atTop (𝓝 0) := by
  obtain ⟨hv,hb,_⟩ := unit_speed ha h
  refine mean_limit (Y := fun n ω => height (Z ω) n x / n) hv
    (fun n => (prefix_integrable h n (fun p => p x)).div_const _) ?_ ?_ (count_lower ha h x)
  · filter_upwards [h.fits_ae ha] with ω hw n
    exact div_nonneg (run_grows (hw n) 0 x) (Nat.cast_nonneg _)
  · intro n
    rw [integral_div]
    exact ratio_mean_le (Nat.cast_nonneg _) hv (hb n x)

end TetrominoDeposition.Ring
