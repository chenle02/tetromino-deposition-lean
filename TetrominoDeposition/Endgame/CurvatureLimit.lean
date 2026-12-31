/-
Le Chen. Pass from a sufficient search radius to deterministic radii. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureSections
public import TetrominoDeposition.Endgame.CurvatureTransfer
public import TetrominoDeposition.Endgame.CurvatureUpper

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0} {D : LocalData Ω}
  {t : ℕ} {N : Ω → ℕ} {α : unitInterval}

/-- At fixed clocks the two inner integrals eventually agree. Before
they agree both radii are at most N. This is the only place where the
random radius must be compared with deterministic radii. -/
lemma disappearing (h : Covers P D t N) (hw : Gaussian.Walk ν d)
    {f : Ω × Profile ℝ → ℝ} (hf : MemLp f 2 (P.prod ν)) :
    Tendsto (fun r : ℕ => ∫ w, row ν d f (max (N w) r) w - row ν d f r w ∂P)
      atTop (𝓝 0) := by
  have hm (k : ℕ) : AEStronglyMeasurable (row ν d f k) P :=
    (test_product hw hf k).integral_prod_left.aestronglyMeasurable
  have hm' (k : ℕ) : AEStronglyMeasurable (fun w => row ν d f (max (N w) k) w) P := by
    have hh : Measurable (fun p : ℕ × Ω => (hm p.1).mk _ p.2) :=
      measurable_from_prod_countable_right fun j => (hm j).measurable_mk
    refine (hh.comp ((h.meas.max (measurable_const (a := k))).prodMk measurable_id)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_all_iff.mpr fun j => (hm j).ae_eq_mk] with w he
    exact (he (max (N w) k)).symm
  have hi := budget_int h d hf
  have he := tendsto_integral_of_dominated_convergence
    (F := fun (r : ℕ) w => row ν d f (max (N w) r) w - row ν d f r w)
    (f := fun _ => 0) (μ := P) (fun w => budget ν d f N w + budget ν d f N w)
    (fun r => (hm' r).sub (hm r)) (hi.add hi) (by
      intro r
      filter_upwards [hf.integrable_sq.prod_right_ae] with w hsq
      rcases le_total r (N w) with hr | hr
      · rw [max_eq_left hr]
        exact (norm_sub_le _ _).trans (add_le_add (row_le hw w hsq le_rfl) (row_le hw w hsq hr))
      · rw [max_eq_right hr]
        rw [sub_self, norm_zero]
        have hn : 0 ≤ budget ν d f N w := (norm_nonneg _).trans (row_le hw w hsq le_rfl)
        exact add_nonneg hn hn) (by
      filter_upwards with w
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (N w)] with r hr
      simp [max_eq_right hr])
  simpa only [integral_zero] using he

lemma covariance_limit (hc : MarkedClocks α P D.N D.A) (hw : Gaussian.Walk ν d)
    (hd : 0 < d) (hl : LocalBounds P D ν) : CovLimit P D ν d := by
  intro t
  obtain ⟨N, h⟩ := exists_cover hc t
  have hf := gain_L2 hl t
  have he := disappearing h hw hf
  have e (r : ℕ) : (∫ w, row ν d (D.gain t 0) (max (N w) r) w -
      row ν d (D.gain t 0) r w ∂P) = (d : ℝ)^2 * D.response P ν t - D.gainCov P ν t r := by
    obtain ⟨_, _, hi, hr⟩ := (h.enlarge r).mean_deriv hc hw hd hl
    have h₁ : Integrable (fun w => row ν d (D.gain t 0) (max (N w) r) w) P :=
      hi.integral_prod_left
    have h₂ : Integrable (row ν d (D.gain t 0) r) P :=
      (test_product hw hf r).integral_prod_left
    rw [integral_sub h₁ h₂, integral_row hw hf, hr, integral_prod _ hi]
    rfl
  simp_rw [e] at he
  have hs := (tendsto_const_nhds (x := (d : ℝ)^2 * D.response P ν t)).sub he
  simpa using hs

end TetrominoDeposition.Endgame.Curvature
