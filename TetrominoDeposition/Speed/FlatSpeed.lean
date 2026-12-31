/-
Le Chen. The mean launch rate under a slope limit is the mean speed at the random slope (I7,
step (d)): E_ν q₀ = E_ν speed(u + A). The linear gain identity gives the mean gain n·E_ν q₀;
replacing the profile by the flat profile of slope A costs o(n) (`replace_small`); the flat
mean gain is the mean score at slope u + A (`integral_evolveAt_flat`), and dividing by n the
limit is E_ν speed(u + A) by dominated convergence. Book, Chapter 14, L:power-invariant, step
(d).
-/
module

public import TetrominoDeposition.Speed.ShortLimit
public import TetrominoDeposition.Cell.SpeedTilt
public import TetrominoDeposition.Speed.FlatGain
public import TetrominoDeposition.Speed.GainReplace
public import TetrominoDeposition.Speed.SpeedRatio

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

/-- A crude Lipschitz bound for the speed (the proved tilt bound, 96e). -/
lemma speed_lip (X : Diagram Ω) (u v : ℝ) :
    |X.speed u - X.speed v| ≤ 96 * Real.exp 1 / X.d ^ 2 * |u - v| := by
  have hd0 := d_pos X
  have h := speed_tilt (cell_inputs X.clocks) .output (u / X.d) (v / X.d)
  unfold Diagram.speed velocity
  rw [show lineSpeed X.law X.N (marks ∘ X.B) .output (u / X.d) / X.d - X.drift -
      (lineSpeed X.law X.N (marks ∘ X.B) .output (v / X.d) / X.d - X.drift) =
      (lineSpeed X.law X.N (marks ∘ X.B) .output (u / X.d) -
        lineSpeed X.law X.N (marks ∘ X.B) .output (v / X.d)) / X.d by ring,
    abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  rw [show u / X.d - v / X.d = (u - v) / X.d by ring, abs_div, abs_of_pos hd0] at h
  calc _ ≤ 96 * Real.exp 1 * (|u - v| / X.d) := h
    _ = _ := by field_simp

lemma speed_cont (X : Diagram Ω) : Continuous X.speed := by
  have hd0 := d_pos X
  refine (LipschitzWith.of_dist_le_mul (K := ⟨96 * Real.exp 1 / X.d ^ 2, by positivity⟩)
    fun u v => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  exact speed_lip X u v

/-- The mean ratio is squeezed between −drift and the speed. -/
lemma mean_div_abs_le (X : Diagram Ω) (v : ℝ) (n : ℕ) :
    |X.mean n v / n| ≤ |X.speed v| + |X.drift| := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp only [Nat.cast_zero, div_zero, abs_zero]; positivity
  have hn : (0:ℝ) < n := by exact_mod_cast h
  have hd0 := d_pos X
  have hup : X.mean n v / n ≤ X.speed v := by
    rw [div_le_iff₀ hn, mul_comm]; exact mean_le X v hn.le
  have hlo : -X.drift ≤ X.mean n v / n := by
    rw [le_div_iff₀ hn, mean_eq]
    have := meanAt_nonneg X v n
    nlinarith
  rw [abs_le]
  constructor
  · have := le_abs_self X.drift
    have := abs_nonneg (X.speed v)
    linarith
  · have := le_abs_self (X.speed v)
    have := abs_nonneg X.drift
    linarith

theorem q0_eq_speed (hl : SlopeLimit X u ν) {A : Profile ℝ → ℝ} (hA : Integrable A ν)
    (hinv : (A ∘ shiftMap) =ᵐ[ν] A)
    (hfwd : Tendsto (fun n : ℕ => ∫ P, |(n:ℝ)⁻¹ * (P n - P 0) - A P| ∂ν) atTop (𝓝 0)) :
    ∫ P, q0At X u 0 P ∂ν = ∫ P, X.speed (u + A P) ∂ν := by
  have := hl.1
  have := X.prob
  have hd0 := d_pos X
  set Q := ∫ P, q0At X u 0 P ∂ν
  set Am := hA.aestronglyMeasurable.mk A
  have hAm : StronglyMeasurable Am := hA.aestronglyMeasurable.stronglyMeasurable_mk
  have hAe : A =ᵐ[ν] Am := hA.aestronglyMeasurable.ae_eq_mk
  have hAmi : Integrable Am ν := hA.congr hAe
  have hAz : ∀ᵐ z ∂(ν.prod X.law), A z.1 = Am z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hAe
  have hpin : ∀ᵐ z ∂(ν.prod X.law), z.1 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae hl.2.1
  -- the flat evolution and its measurability
  set f : ℕ → Profile ℝ × Ω → ℝ := fun n z => evolveAt X u n (fun i => Am z.1 * i) z.2 0
  have hfm (n : ℕ) : Measurable (f n) := by
    have hs : Measurable fun z : Profile ℝ × Ω => ((fun i : ℤ => Am z.1 * i), z.2) :=
      (Measurable.of_eval fun i => (hAm.measurable.comp measurable_fst).mul_const _).prodMk
        measurable_snd
    exact (measurable_pi_apply 0).comp ((evolveAt_measurable X u n).comp hs)
  set e : ℕ → Profile ℝ × Ω → ℝ := fun n z => evolveAt X u n z.1 z.2 0
  have hei (n : ℕ) : Integrable (e n) (ν.prod X.law) :=
    (gain_integrable hl n 0).congr (hpin.mono fun z h => by simp [e, h])
  have heQ (n : ℕ) : ∫ z, e n z ∂(ν.prod X.law) = n * Q := by
    have h := meanGain_eq hl 0 (t := n) (Nat.cast_nonneg n)
    unfold meanGain at h
    rw [← h]
    exact integral_congr_ae (hpin.mono fun z hz => by simp [gain0, e, hz])
  -- the flat mean as a function of the profile
  set F : ℕ → Profile ℝ → ℝ := fun n P => X.mean n (u + Am P)
  have hFint (n : ℕ) (P : Profile ℝ) : ∫ ω, f n (P, ω) ∂X.law = F n P := by
    simp only [f, F]
    exact integral_evolveAt_flat X u (Am P) n
  have hFm (n : ℕ) : Measurable (F n) := by
    have h := StronglyMeasurable.integral_prod_right' (ν := X.law) (f := f n)
      (hfm n).stronglyMeasurable
    have e : (fun P => ∫ ω, f n (P, ω) ∂X.law) = F n := funext (hFint n)
    rw [e] at h
    exact StronglyMeasurable.measurable h
  -- step 1: (1/n) ∫ F n → Q
  have hstep1 : Tendsto (fun n : ℕ => (∫ P, F n P ∂ν) / n) atTop (𝓝 Q) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := replace_small X hl hA hinv hfwd (δ := ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := le_of_max_le_left hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    have hn0 : (0:ℝ) < n := by linarith
    have hb := hN n hnN
    -- e − f has the replace bound
    have hdiff : ∫⁻ z, ENNReal.ofReal ‖e n z - f n z‖ ∂(ν.prod X.law) ≤
        ENNReal.ofReal (ε / 2 * n) := by
      refine le_of_eq_of_le (lintegral_congr_ae ?_) hb
      filter_upwards [hAz] with z hz
      simp only [e, f, Real.norm_eq_abs, ← hz]
    have hdi : Integrable (fun z => e n z - f n z) (ν.prod X.law) :=
      ⟨((hei n).aestronglyMeasurable.sub (hfm n).aestronglyMeasurable),
        (hasFiniteIntegral_iff_norm _).2 (hdiff.trans_lt ENNReal.ofReal_lt_top)⟩
    have hfi : Integrable (f n) (ν.prod X.law) :=
      ((hei n).sub hdi).congr (Eventually.of_forall fun z => by simp)
    have hfF : ∫ z, f n z ∂(ν.prod X.law) = ∫ P, F n P ∂ν := by
      rw [integral_prod _ hfi]
      exact integral_congr_ae (Eventually.of_forall fun P => hFint n P)
    have habs : |n * Q - ∫ P, F n P ∂ν| ≤ ε / 2 * n := by
      rw [← heQ n, ← hfF, ← integral_sub (hei n) hfi, ← Real.norm_eq_abs]
      refine (norm_integral_le_lintegral_norm _).trans ?_
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hdiff
    rw [Real.dist_eq]
    have : |(∫ P, F n P ∂ν) / n - Q| = |n * Q - ∫ P, F n P ∂ν| / n := by
      rw [← abs_of_pos hn0, ← abs_div, abs_of_pos hn0, abs_sub_comm]
      congr 1
      field_simp
    rw [this, div_lt_iff₀ hn0]
    nlinarith [mul_pos hε hn0]
  -- step 2: dominated convergence
  have hL := (speed_lip X)
  have hbound : Integrable (fun P => |X.speed u| + 96 * Real.exp 1 / X.d ^ 2 * |Am P| +
      |X.drift|) ν :=
    ((integrable_const _).add (hAmi.abs.const_mul _)).add (integrable_const _)
  have hstep2 : Tendsto (fun n : ℕ => ∫ P, F n P / n ∂ν) atTop
      (𝓝 (∫ P, X.speed (u + Am P) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => ((hFm n).div_const _).aestronglyMeasurable) hbound
      (fun n => Eventually.of_forall fun P => ?_) (Eventually.of_forall fun P => ?_)
    · rw [Real.norm_eq_abs]
      refine (mean_div_abs_le X (u + Am P) n).trans ?_
      have h1 := hL (u + Am P) u
      rw [show u + Am P - u = Am P by ring] at h1
      have h2 := abs_sub_abs_le_abs_sub (X.speed (u + Am P)) (X.speed u)
      linarith
    · exact (mean_ratio_tendsto X (u + Am P)).comp tendsto_natCast_atTop_atTop
  have hsame : (fun n : ℕ => ∫ P, F n P / n ∂ν) = fun n => (∫ P, F n P ∂ν) / n := by
    funext n; exact integral_div _ _
  rw [hsame] at hstep2
  rw [tendsto_nhds_unique hstep1 hstep2]
  exact integral_congr_ae (hAe.mono fun P h => by simp [h])

end TetrominoDeposition.Speed
