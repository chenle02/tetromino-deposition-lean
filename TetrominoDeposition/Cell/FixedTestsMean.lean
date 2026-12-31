/-
Le Chen. FixedTests step 1: norms of the centered score, the first test from the definition
of D, and the third test (convexity and Markov). Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedTestsTarget
public import TetrominoDeposition.Cell.MeanHinge
public import TetrominoDeposition.Cell.RealMeanBound
public import TetrominoDeposition.Cell.ScoreConvex
public import TetrominoDeposition.Cell.EvenVelocity

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell.FixedTests

open Graphical Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The second norm as the square root of the second moment. -/
lemma l2_eq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (eLpNorm f 2 P).toReal = Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofReal
    (by positivity), Real.sqrt_eq_rpow]
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp [Real.norm_eq_abs, sq_abs]
  · norm_num

/-- First mean below second norm (probability space). -/
lemma l1_le_l2 {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ (eLpNorm f 2 P).toReal := by
  have h1 : MemLp f 1 P := hf.mono_exponent (by norm_num)
  have he := h1.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one] at he
  have hle : eLpNorm f 1 P ≤ eLpNorm f 2 P := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have := ENNReal.toReal_mono hf.eLpNorm_ne_top hle
  rw [he] at this
  simp only [inv_one, Real.rpow_one] at this
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] at this
  simpa [Real.norm_eq_abs] using this

variable {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

/-- The centered score at age s. -/
abbrev cen (N : Ω → Counts) (M : Ω → Bits) (v : ℝ) (s : Time) : Ω → ℝ :=
  fun ω => scoreFromZero N (marks ∘ M) .output 0 0 s ω - (s:ℝ) * v

/-- The supremum in D is bounded under `CenteredScores`, so each age's
second norm is at most D − B. -/
lemma norm_le_allowance {C : ℝ}
    (hC : ∀ s : Time, (eLpNorm (cen N M v s) 2 P).toReal ≤ C * (1 + s))
    (B : ℝ → ℝ) {s t : Time} (hst : s ≤ t) :
    (eLpNorm (cen N M v s) 2 P).toReal ≤ firstAllowance P N M v B t - B t := by
  have hb : BddAbove (range fun r : Iic t => (eLpNorm (cen N M v r) 2 P).toReal) := by
    refine ⟨max 0 (C * (1 + t)), ?_⟩
    rintro _ ⟨⟨r, hr⟩, rfl⟩
    have h0 := hC r
    by_cases hc : 0 ≤ C
    · exact (h0.trans (mul_le_mul_of_nonneg_left (by simpa using hr) hc)).trans
        (le_max_right _ _)
    · have : C * (1 + (r:ℝ)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (by positivity)
      exact (h0.trans this).trans (le_max_left _ _)
  simp only [firstAllowance, add_sub_cancel_left]
  exact le_ciSup hb (⟨s, hst⟩ : Iic t)

/-- The supremum part of D is nonnegative. -/
lemma le_allowance (B : ℝ → ℝ) (t : Time) : B t ≤ firstAllowance P N M v B t := by
  simp only [firstAllowance, le_add_iff_nonneg_right]
  exact Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg

/-- Test 1: the mean absolute centered score at any age s ≤ t is at most
D − B ≤ K. -/
lemma test_one {C : ℝ}
    (hm : ∀ s : Time, MemLp (cen N M v s) 2 P)
    (hC : ∀ s : Time, (eLpNorm (cen N M v s) 2 P).toReal ≤ C * (1 + s))
    (B : ℝ → ℝ) {s t : Time} (hst : s ≤ t) :
    ∫ ω, |cen N M v s ω| ∂P ≤ firstAllowance P N M v B t - B t :=
  (l1_le_l2 (hm s)).trans (norm_le_allowance hC B hst)

/-- Test 3. The tilted scores beat twice the flat one pathwise (convexity),
their means are at most t v(±h) = t v(h) (`mean_below_speed`, evenness), so
the nonnegative excess has mean at most 2 t κ(h) + 2 E|S₀ − t v(0)|.
With t κ(h) ≤ D and E|S₀ − t v(0)| ≤ D, Markov at K gives 12 D / K. -/
lemma test_three (hmc : MarkedClocks α P N M) (t : Time) (h D K : ℝ) (hK : 0 < K)
    (hk : (t:ℝ) * kappa (velocity P N (marks ∘ M)) h ≤ D)
    (hy : ∫ ω, |cen N M (velocity P N (marks ∘ M) 0) t ω| ∂P ≤ D) :
    P.real {ω | K < scoreFromZero N (marks ∘ M) .output h 0 t ω +
      scoreFromZero N (marks ∘ M) .output (-h) 0 t ω -
        2 * (t:ℝ) * velocity P N (marks ∘ M) 0} ≤ 12 * D / K := by
  set v := velocity P N (marks ∘ M)
  set S := scoreFromZero N (marks ∘ M) .output
  have hi := cell_inputs hmc
  let X := fun ω => S h 0 t ω + S (-h) 0 t ω - 2 * S 0 0 t ω
  let Y := fun ω => S 0 0 t ω - (t:ℝ) * v 0
  have iS (u : ℝ) : Integrable (S u 0 t) P := Competition.score_int hmc t 0 u
  have iX : Integrable X P := ((iS h).add (iS (-h))).sub ((iS 0).const_mul 2)
  have iY : Integrable Y P := (iS 0).sub (integrable_const _)
  have hX0 : 0 ≤ᵐ[P] X := by
    filter_upwards [search_event hi.1] with ω hw
    have hc := (lineScore_convex hw.1 hw.2 ((marks ∘ M) ω) 0 (initialWindow t) .output).2
      (mem_univ h) (mem_univ (-h)) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hc
    have e : (1/2 : ℝ) * h + 1/2 * -h = 0 := by ring
    rw [e] at hc
    show 0 ≤ S h 0 t ω + S (-h) 0 t ω - 2 * S 0 0 t ω
    simp only [S, scoreFromZero] at hc ⊢
    linarith
  have hmean : ∫ ω, X ω ∂P ≤ 4 * D := by
    have e1 := mean_below_speed hi .output h 0 t
    have e2 := mean_below_speed hi .output (-h) 0 t
    have hev : v (-h) = v h := cell_even hmc h
    have hY1 : -(∫ ω, Y ω ∂P) ≤ D := by
      have := integral_mono iY.neg iY.abs (fun ω => neg_le_abs (Y ω))
      simp only [Pi.neg_apply, integral_neg] at this
      exact this.trans hy
    have eY : ∫ ω, Y ω ∂P = ∫ ω, S 0 0 t ω ∂P - (t:ℝ) * v 0 := by
      simp only [Y]; rw [integral_sub (iS 0) (integrable_const _)]; simp
    have eX : ∫ ω, X ω ∂P = ∫ ω, S h 0 t ω ∂P + ∫ ω, S (-h) 0 t ω ∂P -
        2 * ∫ ω, S 0 0 t ω ∂P := by
      have iA : Integrable (fun ω => S h 0 t ω + S (-h) 0 t ω) P := (iS h).add (iS (-h))
      have iB : Integrable (fun ω => 2 * S 0 0 t ω) P := (iS 0).const_mul 2
      simp only [X]
      rw [integral_sub iA iB, integral_add (iS h) (iS (-h)), integral_const_mul]
    simp only [kappa] at hk
    change ∫ ω, S h 0 t ω ∂P ≤ v h * t at e1
    change ∫ ω, S (-h) 0 t ω ∂P ≤ v (-h) * t at e2
    rw [hev] at e2
    nlinarith
  -- the event lies in {K/2 ≤ X} ∪ {K/4 ≤ |Y|}
  have hsub : {ω | K < S h 0 t ω + S (-h) 0 t ω - 2 * (t:ℝ) * v 0} ⊆
      {ω | K/2 ≤ X ω} ∪ {ω | K/4 ≤ |Y ω|} := by
    intro ω hω
    simp only [mem_setOf_eq] at hω
    by_contra hc
    simp only [mem_union, mem_setOf_eq, not_or, not_le] at hc
    have := (abs_lt.1 hc.2).2
    simp only [X, Y] at hc this
    linarith
  have m1 := mul_meas_ge_le_integral_of_nonneg hX0 iX (K/2)
  have m2 := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω =>
    abs_nonneg (Y ω)) iY.abs (K/4)
  have hy' : ∫ ω, |Y ω| ∂P ≤ D := hy
  have hD : 0 ≤ D := (integral_nonneg fun ω => abs_nonneg (Y ω)).trans hy'
  calc P.real _ ≤ P.real ({ω | K/2 ≤ X ω} ∪ {ω | K/4 ≤ |Y ω|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ P.real {ω | K/2 ≤ X ω} + P.real {ω | K/4 ≤ |Y ω|} := measureReal_union_le _ _
    _ ≤ 12 * D / K := by
        rw [le_div_iff₀ hK]
        nlinarith

end TetrominoDeposition.Cell.FixedTests
