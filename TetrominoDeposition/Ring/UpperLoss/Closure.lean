/-
Le Chen. The upper bound on the speed loss of the ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.UpperLoss.Letters
public import TetrominoDeposition.Ring.ConditionalReturn.Closure
public import TetrominoDeposition.Ring.IndexBound
public import TetrominoDeposition.Ring.ModelClosure
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical UpperLoss

/-- The clock total at time zero vanishes almost surely, so the window word
on (0,T] is the whole word up to T. -/
lemma UpperLoss.total_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} (hm : MarkedClocks α P N M)
    (L : ℕ) [NeZero L] : ∀ᵐ ω ∂P, total (sites L (N ω)) 0 = 0 := by
  filter_upwards [hm.1.2.1] with ω hω
  simp [total, sites, (hω _).1]

/-- From the rate one clocks of the ring: the expected height at the origin
after Poisson time T is at most T times the ring speed. -/
lemma UpperLoss.height_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits}
    (hm : MarkedClocks α P N M) (L : ℕ) [NeZero L] (hL : 3 ≤ L) (T : Time) (hT : 0 < (T:ℝ))
    (hx : Integrable (fun ω => run (Lift.word L (N ω) (M ω) T) 0 0) P) :
    (∫ ω, run (Lift.word L (N ω) (M ω) T) 0 0 ∂P) ≤
      (L:ℝ) * launchSpeed L (Cell.cellLaw α) * T := by
  obtain ⟨hz, hi⟩ := letters_law L hm
  have ha : Admissible L (Cell.cellLaw α) := ((modelAndClocks.{0} L hL).2.1) α
  have hx' : Integrable
      (fun ω => height (letters L N M ω) (total (sites L (N ω)) T) 0) P := hx
  have h := clock_ratio_upper ha hz hm.1 hi 0 T hx'
  rw [integral_div] at h
  have h' : (∫ ω, height (letters L N M ω) (total (sites L (N ω)) T) 0 ∂P) ≤
      (L:ℝ) * launchSpeed L (Cell.cellLaw α) * T := (div_le_iff₀ hT).mp h
  exact h'

/-- P:rc-speed, first half. -/
theorem upperLoss.{u} : UpperLoss.{u} := by
  intro α hα
  obtain ⟨hex, hcr⟩ := conditionalReturn.{u} α hα
  refine ⟨hex, ?_⟩
  intro B t₀ a R A c hB hA hc C p hC hp
  obtain ⟨K, hK, hKs⟩ := hcr B t₀ a R A c hB hA hc C p 1 hC hp le_rfl
  refine ⟨K, hK, ?_⟩
  intro Ω _ P _ N M hm v hpen hjoin L _ hL T hT hBT
  have ht₀ : (1:ℝ) ≤ t₀ := hB.1
  have hT0 : 0 ≤ T := by linarith
  set T' : Time := ⟨T, hT0⟩ with hT'
  have hTT : ((T':ℝ) : ℝ) = T := rfl
  have hb : 0 < B T := hB.2.2.2.1 T hT
  have hsq : B T = Real.sqrt (L:ℝ) := by
    rw [← hBT, Real.sqrt_sq hb.le]
  -- ConditionalReturn on the window (0,T] at x = 0 with q = 1.
  have hw := hKs Ω P N M hm hpen hjoin L hL 0 T' zero_le
  simp only [NNReal.coe_zero, sub_zero, hTT] at hw
  obtain ⟨-, -, -, -, hY, hnorm⟩ := hw hT (by rw [hBT]) 0
  simp only [ENNReal.ofReal_one] at hY hnorm
  set H := fun ω => run ((Lift.word L (N ω) (M ω) T').drop (total (sites L (N ω)) 0)) 0
    ((0:ℤ) : ZMod L) with hH
  have hYi : Integrable (fun ω => H ω - v * T) P := memLp_one_iff_integrable.mp hY
  have hHi : Integrable H P := by
    convert hYi.add (integrable_const (v * T)) using 1
    funext ω
    simp
  have hlp : (∫ ω, |H ω - v * T| ∂P) ≤ K * B T := by
    have hY1 : lpNorm (fun ω => H ω - v * T) 1 P ≤ K * B T :=
      (le_add_of_nonneg_left lpNorm_nonneg).trans hnorm
    rw [lpNorm_one_eq_integral_norm hYi.aestronglyMeasurable] at hY1
    simpa only [Real.norm_eq_abs] using hY1
  have hlow : v * T - K * B T ≤ ∫ ω, H ω ∂P := by
    have hle : (∫ ω, -|H ω - v * T| ∂P) ≤ ∫ ω, (H ω - v * T) ∂P :=
      integral_mono hYi.abs.neg hYi fun ω => neg_abs_le _
    rw [integral_neg, integral_sub hHi (integrable_const _), integral_const,
      probReal_univ, one_smul] at hle
    linarith
  -- The same height from the whole word, almost surely.
  have hae : (fun ω => run (Lift.word L (N ω) (M ω) T') 0 0) =ᵐ[P] H := by
    filter_upwards [UpperLoss.total_zero hm L] with ω hω
    simp [hH, hω]
  have hup := UpperLoss.height_le hm L hL T' (by rw [hTT]; linarith)
    ((integrable_congr hae).mpr hHi)
  rw [integral_congr_ae hae, hTT] at hup
  have hTpos : 0 < T := by linarith
  rw [← hsq, le_div_iff₀ hTpos]
  nlinarith
