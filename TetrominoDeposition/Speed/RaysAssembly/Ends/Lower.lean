/-
Le Chen. A2 (AffineEnds), part 8: the pointwise lower bound on Y through the straight winner,
and the mean of the initial-profile increment along it. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Ends.Tails
public import TetrominoDeposition.Speed.RaysAssembly.Ends.Stop

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

namespace Rays.Ends

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The ω-part of the lower bound: centred winner score and slope error. -/
def gpart (e u ν T : ℝ) (ω : Ω) : ℝ :=
  (-(X.score 0 T u 0 ω - T * X.speed u) + |e - u| * |(wstart X u T ω : ℝ) - T * ν|) / D X u T

/-- The distance from the winner start to ⌊Tν⌋. -/
def gap (u ν T : ℝ) (ω : Ω) : ℕ := (wstart X u T ω - ⌊T * ν⌋).natAbs

/-- The profile part, bounded by a window maximum of the shifted profile. -/
def hpart (u ν T : ℝ) (z : Profile ℝ × Ω) : ℝ :=
  wmax (repin (shift ⌊T * ν⌋ z.1)) (gap X u ν T z.2) / D X u T

lemma incr_le_wmax (P : Profile ℝ) (x b : ℤ) :
    |P x - P b| ≤ wmax (repin (shift b P)) (x - b).natAbs := by
  have h := le_wmax (repin (shift b P)) (j := x - b) (le_of_eq (Int.abs_eq_natAbs _))
  simpa [repin, shift] using h

lemma speed_line {l r u ν h e : ℝ} (hp : Piece X l r u ν h) (he : e = l ∨ e = r) :
    X.speed e = X.speed u + ν * (e - u) := by
  have hh := hp.pos
  apply hp.line
  rcases he with rfl | rfl
  · exact ⟨le_rfl, by linarith [hp.left, hp.right]⟩
  · exact ⟨by linarith [hp.left, hp.right], le_rfl⟩

/-- On good clocks, −Y is at most the ω-part plus the profile part. -/
lemma neg_Y_le {l r u ν h e T : ℝ} (hp : Piece X l r u ν h) (he : e = l ∨ e = r)
    (hD : 0 < D X u T) {z : Profile ℝ × Ω} (hg : good (X.N z.2) ∧ exactDepth (X.N z.2)) :
    -Y X e u ν T z ≤ gpart X e u ν T z.2 + hpart X u ν T z := by
  have hw := (winner X hg.1 hg.2 u T).tilt e
  have hev := evolveAt_ge X hg.1 e T z.1 hw
  have hs := speed_line X hp he
  have hinc := incr_le_wmax z.1 (wstart X u T z.2) ⌊T * ν⌋
  have hab : -((e - u) * ((wstart X u T z.2 : ℝ) - T * ν)) ≤
      |e - u| * |(wstart X u T z.2 : ℝ) - T * ν| := by
    rw [← abs_mul]; exact neg_le_abs _
  have hab2 := neg_le_abs (z.1 (wstart X u T z.2) - z.1 ⌊T * ν⌋)
  simp only [Y, gpart, hpart, gap]
  rw [← add_div, ← neg_div, div_le_div_iff_of_pos_right hD]
  simp only [Int.cast_zero, sub_zero] at hev
  rw [hs] at *
  nlinarith

lemma gap_measurable (u ν T : ℝ) : Measurable (gap X u ν T) :=
  (Measurable.of_discrete (f := fun x : ℤ => (x - ⌊T * ν⌋).natAbs)).comp (wstart_measurable X u T)

lemma wmax_shift_measurable (b : ℤ) :
    Measurable fun q : Profile ℝ × ℕ => wmax (repin (shift b q.1)) q.2 := by
  refine measurable_from_prod_countable_left
    (f := fun q : Profile ℝ × ℕ => wmax (repin (shift b q.1)) q.2) fun n => ?_
  simp only [wmax, repin, shift]
  exact Measurable.iSup fun j => continuous_abs.measurable.comp
    ((measurable_pi_apply ((j : ℤ) + b)).sub (measurable_pi_apply (0 + b)))

lemma hpart_measurable (u ν T : ℝ) : Measurable (hpart X u ν T) :=
  ((wmax_shift_measurable ⌊T * ν⌋).comp
    (measurable_fst.prodMk ((gap_measurable X u ν T).comp measurable_snd))).div_const _

lemma wmax_mono (P : Profile ℝ) {m n : ℕ} (h : m ≤ n) : wmax P m ≤ wmax P n := by
  have : Nonempty (Finset.Icc (-(m : ℤ)) m) := ⟨⟨0, by simp⟩⟩
  refine ciSup_le fun j => le_wmax P ?_
  have := abs_le.2 (Finset.mem_Icc.1 j.2)
  exact this.trans (by exact_mod_cast h)

variable {X}

/-- Linear growth with slope δ of the mean window maximum. -/
lemma window_linear {μ : Measure (Profile ℝ)} (hS : SpatialMean μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∫ P, wmax P n ∂μ ≤ δ * n + B := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hS.2.eventually (gt_mem_nhds hδ)).and
    (eventually_ge_atTop 1))
  have hnn : ∀ n : ℕ, 0 ≤ ∫ P, wmax P n ∂μ := fun n =>
    integral_nonneg fun P => wmax_nonneg P n
  refine ⟨∫ P, wmax P N ∂μ, hnn N, fun n => ?_⟩
  rcases le_or_gt N n with h | h
  · obtain ⟨h1, h2⟩ := hN n h
    have hn : (0 : ℝ) < n := by exact_mod_cast h2
    have : (∫ P, wmax P n ∂μ) / n < δ := h1
    rw [div_lt_iff₀ hn] at this
    linarith [hnn N]
  · have : ∫ P, wmax P n ∂μ ≤ ∫ P, wmax P N ∂μ :=
      integral_mono (hS.1 n) (hS.1 N) fun P => wmax_mono P h.le
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The mean of the profile part, integrated first over the profile. -/
lemma lintegral_hpart {e u ν T : ℝ} {μ : Measure (Profile ℝ)} [IsProbabilityMeasure μ]
    (hI : SlopeInvariant X e μ) (hS : SpatialMean μ) (hD : 0 ≤ D X u T) :
    ∫⁻ z, ENNReal.ofReal (hpart X u ν T z) ∂(μ.prod X.law) =
      ∫⁻ ω, ENNReal.ofReal ((∫ P, wmax P (gap X u ν T ω) ∂μ) / D X u T) ∂X.law := by
  rw [lintegral_prod_symm (fun z => ENNReal.ofReal (hpart X u ν T z)) (ENNReal.measurable_ofReal.comp (hpart_measurable X u ν T)).aemeasurable]
  congr 1; funext ω
  have hl := (hI.1 ⌊T * ν⌋).2.2
  have hi : Integrable (fun P => wmax P (gap X u ν T ω)) μ := hS.1 _
  have hc : Integrable (fun P => wmax (repin (shift ⌊T * ν⌋ P)) (gap X u ν T ω) / D X u T) μ :=
    (hl.integrable_comp hi).div_const _
  rw [← hl.integral_comp hi.aestronglyMeasurable, ← integral_div]
  rw [show (fun a => ((fun P => wmax P (gap X u ν T ω)) ∘ fun P => repin (shift ⌊T * ν⌋ P)) a /
      D X u T) = fun P => wmax (repin (shift ⌊T * ν⌋ P)) (gap X u ν T ω) / D X u T from rfl,
    ofReal_integral_eq_lintegral_ofReal hc]
  · rfl
  · exact Eventually.of_forall fun P => div_nonneg (wmax_nonneg _ _) hD

end Rays.Ends

end TetrominoDeposition.Speed
