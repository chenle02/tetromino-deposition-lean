/-
Le Chen. Unit 5a of T:power-velocity: the moments of the score at every fraction, D² ≤ V and
the linear growth of the variance on a band. The laws of two realizations agree on functions
of polynomial growth, by the limit theorem along a constant sequence of fractions. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Mix.PowerVelocity.Units
import TetrominoDeposition.Mix.Frac.Speed
import TetrominoDeposition.Mix.FractionZero
import TetrominoDeposition.Mix.PowerUpperProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.PowerVelocity

universe u

open FractionZero PowerUpperProof

/-- The distance to a point has linear growth. -/
lemma growth_dist (m : ℝ) : ∃ (C : ℝ) (p : ℕ), ∀ x : ℝ, |(|x - m|)| ≤ C * (1 + |x|) ^ p :=
  ⟨1 + |m|, 1, fun x => by
    rw [abs_abs, pow_one]
    have := abs_sub x m
    nlinarith [abs_nonneg x, abs_nonneg m]⟩

lemma growth_distSq (m : ℝ) : ∃ (C : ℝ) (p : ℕ), ∀ x : ℝ, |(x - m) ^ 2| ≤ C * (1 + |x|) ^ p :=
  ⟨(1 + |m|) ^ 2, 2, fun x => by
    rw [abs_pow, ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have := abs_sub x m
    nlinarith [abs_nonneg x, abs_nonneg m]⟩

lemma growth_id : ∃ (C : ℝ) (p : ℕ), ∀ x : ℝ, |x| ≤ C * (1 + |x|) ^ p :=
  ⟨1, 1, fun x => by rw [pow_one]; linarith⟩

/-- Two realizations of a score have the same means of functions of polynomial growth. -/
lemma score_means {α : unitInterval} {v : ℝ} {S S' : Type u} [MeasurableSpace S]
    [MeasurableSpace S'] {P : Measure S} {Q : Measure S'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {G : S → ℝ≥0 → ℝ} {G' : S' → ℝ≥0 → ℝ} (h : IsScore α v P G)
    (h' : IsScore α v Q G') (s : ℝ≥0) {F : ℝ → ℝ} (cF : Continuous F)
    (gF : ∃ (C : ℝ) (p : ℕ), ∀ x, |F x| ≤ C * (1 + |x|) ^ p) :
    Integrable (fun ω => F (G ω s)) P ∧ ∫ ω, F (G ω s) ∂P = ∫ ω, F (G' ω s) ∂Q := by
  obtain ⟨i, -, l⟩ := score_limit_at Frac.fractionLimits (α := fun _ => α) tendsto_const_nhds
    (S := fun _ => S) (P := fun _ => P) (G := fun _ => G) (fun _ => h) h' s cF gF
  exact ⟨i 0, tendsto_nhds_unique tendsto_const_nhds l⟩

lemma score_memLp {α : unitInterval} {v : ℝ} {S : Type u} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {G : S → ℝ≥0 → ℝ} (h : IsScore α v P G) (s : ℝ≥0) :
    MemLp (fun ω => G ω s) 2 P := by
  refine (memLp_two_iff_integrable_sq (score_measurable h s).aestronglyMeasurable).2 ?_
  simpa using (score_means h h s (F := fun x => (x - 0) ^ 2) (by fun_prop) (growth_distSq 0)).1

lemma score_var_eq {α : unitInterval} {v : ℝ} {S : Type u} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {G : S → ℝ≥0 → ℝ} (h : IsScore α v P G) (s : ℝ≥0) :
    variance (fun ω => G ω s) P = ∫ ω, (G ω s - ∫ ω', G ω' s ∂P) ^ 2 ∂P :=
  variance_eq_integral (score_measurable h s).aemeasurable

/-- The moments exist at every fraction. -/
theorem scoreSpread_exists (α : unitInterval) : ∃ D V, ScoreSpread.{u} α D V := by
  choose S m P hP G h using fun v => score_exists.{u} α v
  refine ⟨fun s v => ∫ ω, |G v ω s - ∫ ω', G v ω' s ∂P v| ∂P v,
    fun s v => variance (fun ω => G v ω s) (P v), fun v S' _ Q _ G' h' s => ?_⟩
  have e : ∫ ω, G v ω s ∂P v = ∫ ω, G' ω s ∂Q :=
    (score_means (h v) h' s (F := fun x => x) continuous_id growth_id).2
  refine ⟨score_memLp h' s, ?_, ?_⟩
  · simp only [e]
    exact (score_means (h v) h' s (F := fun x => |x - _|) (by fun_prop) (growth_dist _)).2
  · simp only [score_var_eq (h v) s, score_var_eq h' s, e]
    exact (score_means (h v) h' s (F := fun x => (x - _) ^ 2) (by fun_prop) (growth_distSq _)).2

/-- The square of a mean absolute deviation is at most the variance. -/
lemma dev_le_variance {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {X : S → ℝ} (h : MemLp X 2 P) : (∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P) ^ 2 ≤ variance X P := by
  have h1 : MemLp (fun ω => |X ω - ∫ ω', X ω' ∂P|) 2 P := (h.sub (memLp_const _)).abs
  have h2 := variance_nonneg (fun ω => |X ω - ∫ ω', X ω' ∂P|) P
  rw [variance_eq_sub h1] at h2
  rw [variance_eq_integral h.aestronglyMeasurable.aemeasurable]
  simpa [Pi.pow_apply, sq_abs] using h2

/-- The variance is at most the square of the fourth norm about any value. -/
lemma variance_four {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {X : S → ℝ} (mX : Measurable X) {x K : ℝ} (h : MemLp (fun ω => X ω - x) 4 P)
    (b : (eLpNorm (fun ω => X ω - x) 4 P).toReal ≤ K) : variance X P ≤ K ^ 2 := by
  have h2 : MemLp (fun ω => X ω - x) 2 P := h.mono_exponent (by norm_num)
  have a : (eLpNorm (fun ω => X ω - x) 2 P).toReal ≤ K :=
    (ENNReal.toReal_mono h.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le
      (by norm_num : (2 : ENNReal) ≤ 4))).trans b
  have e : ∫ ω, (X ω - x) ^ 2 ∂P = (eLpNorm (fun ω => X ω - x) 2 P).toReal ^ 2 := by
    rw [h2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    have p : 0 ≤ ∫ ω, (X ω - x) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
    rw [← Real.rpow_natCast, ← Real.rpow_mul p]
    norm_num
  calc variance X P = variance (fun ω => X ω - x) P :=
        (variance_sub_const mX.aestronglyMeasurable x).symm
    _ ≤ ∫ ω, (X ω - x) ^ 2 ∂P := variance_le_expectation_sq h2.aestronglyMeasurable
    _ ≤ K ^ 2 := by rw [e]; exact pow_le_pow_left₀ ENNReal.toReal_nonneg a 2

theorem spreadSupply : SpreadSupply.{u} := by
  obtain ⟨ω, U, γ, C, -, -, hU, hγ, hC, h⟩ := powerUpperAll.{u}
  refine ⟨scoreSpread_exists, U, hU, fun α D V hs =>
    ⟨fun s v => ?_, fun v hv => ⟨C ^ 2, fun s h1 => ?_⟩⟩⟩
  · obtain ⟨S, _, P, _, G, hG⟩ := score_exists.{u} α v
    obtain ⟨m, eD, eV⟩ := hs v S P G hG s
    rw [eD, eV]
    exact ⟨integral_nonneg fun _ => abs_nonneg _, dev_le_variance m⟩
  · obtain ⟨S, _, P, _, G, hG⟩ := score_exists.{u} α v
    obtain ⟨-, -, eV⟩ := hs v S P G hG s
    obtain ⟨⟨g, -, -, norms⟩, -⟩ := h α
    obtain ⟨m, b⟩ := norms v hv S P G hG s h1
    have s1 : (1 : ℝ) ≤ s := by exact_mod_cast h1
    rw [eV]
    refine (variance_four (score_measurable hG s) m b).trans ?_
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul s.coe_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (s : ℝ) ^ ((1 / 2 - γ) * (2 : ℕ)) ≤ (s : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le s1 (by push_cast; linarith)
      _ = s := Real.rpow_one _

end TetrominoDeposition.Mix.PowerVelocity
