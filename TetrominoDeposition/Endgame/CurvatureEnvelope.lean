/-
Le Chen. A single integrable bound at each positive or zero age. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureWalk
public import TetrominoDeposition.Endgame.CurvatureDomination

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {t : ℕ} {N : Ω → ℕ} {ν : Gaussian.Law} [IsProbabilityMeasure ν]
  {d : ℝ≥0} {α : unitInterval}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
/-- A large horizon in LocalBounds covers even the small ages. -/
lemma gain_L2 (h : LocalBounds P D ν) (t : ℕ) :
    MemLp (D.gain t 0) 2 (P.prod ν) := by
  obtain ⟨_, _, he⟩ := h.1 2 (by norm_num)
  obtain ⟨n, hn, htn⟩ := (he.and (eventually_ge_atTop t)).exists
  have ht : (t : Time) ≤ 2 * (n : Time) := by
    rw [two_mul]
    exact (Nat.cast_le.mpr htn).trans (le_add_of_nonneg_right bot_le)
  obtain ⟨hm, hi, -⟩ := hn t ht 0
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  simpa only [Real.rpow_two, sq_abs] using hi

def linear (N : Ω → ℕ) (v : ℝ) (w : Ω × Profile ℝ) := across N w / v

def quadratic (N : Ω → ℕ) (v : ℝ) (w : Ω × Profile ℝ) := 2 * N w.1 / v

omit [IsProbabilityMeasure P] in
lemma Covers.envelope (h : Covers P D t N) (hw : Gaussian.Walk ν d) (hd : 0 < d)
    (hc : MarkedClocks α P D.N D.A) (hl : LocalBounds P D ν) :
    Dominated (P.prod ν) (D.gain t 0) (linear N d) (quadratic N d) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm : Measurable (linear N d) := (across_meas h.meas).div_const _
  have hn : Measurable (quadratic N d) :=
    (measurable_const.mul ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (h.meas.comp measurable_fst))).div_const _
  refine ⟨gain_meas hc t 0, hm, hn, ?_⟩
  let E := fun w => Real.exp (3 * (|linear N d w| + |quadratic N d w|))
  have he : MemLp E 2 (P.prod ν) := by
    have m : Measurable E := (measurable_const.mul (hm.norm.add hn.norm)).exp
    apply (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr
    refine (h.exp_abs hw (12 / d) (6 / d)).congr ?_
    filter_upwards with w
    dsimp [E, linear, quadratic]
    rw [sq, ← Real.exp_add, abs_div, abs_of_pos hd', abs_of_nonneg
      (by positivity : 0 ≤ 2 * (N w.1 : ℝ) / d)]
    congr 1
    ring
  exact (gain_L2 hl t).norm.integrable_mul (he.const_mul 2)

def weighted (D : LocalData Ω) (t : ℕ) (N : Ω → ℕ) (v : ℝ)
    (p : ℝ) (w : Ω × Profile ℝ) :=
  kernel (D.gain t 0 w) (linear N v w) (quadratic N v w) p

def centered (N : Ω → ℕ) (v : ℝ) (w : Ω × Profile ℝ) :=
  (across N w)^2 - 2 * N w.1 * v

omit [MeasurableSpace Ω] in
lemma scaled_kernel {v : ℝ} (hv : 0 < v) (g : ℝ) (w : Ω × Profile ℝ) :
    v^2 * (g * ((linear N v w)^2 - quadratic N v w)) = g * centered N v w := by
  unfold linear quadratic centered
  field_simp

end TetrominoDeposition.Endgame.Curvature
