/-
Le Chen. FixedTests step 2, the path term of the mean: E G_s ≤ s v + C K. Book, Chapter 15
(the expression in parentheses has mean at most C D, by the path bound at threshold z D). Here
G_s is the larger of the two tilted flat scores at slopes ±h/2 (`FixedSecond.tiltMax` at B =
1/h), and the input is the `testExcess` tail of `PhysicalAllowance` at one terminal site,
transferred to age s ≤ t by `FixedTails.high_bound`.

Proved here, with no holes:
* `exp_sq`: C e^{−cz} ≤ (2C/c²)/z² for z > 0;
* `tilt_tail`: P{z K + s v < G_s} ≤ C e^{−cz} for z ≥ 1;
* `tilt_mean`: E G_s ≤ s v + 2 (1 + 2C/c²) K (layer cake, `Chord.layer_moment`).
With K = M₀ D from step 1 this is the hypothesis E G_s ≤ s v + b of
`FixedSecond.gap` with b = 2 (1 + 2C/c²) M₀ D.
-/
module

public import TetrominoDeposition.Cell.FixedSecondMean
public import TetrominoDeposition.Cell.FixedTailsRisk
public import TetrominoDeposition.Cell.LayerMoment

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell.FixedSecond

open Graphical Endgame FixedTails

/-- An exponential tail is below an inverse square. -/
lemma exp_sq {c C z : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hz : 0 < z) :
    C * Real.exp (-(c*z)) ≤ 2*C/c^2 / z^2 := by
  have hx : 0 < c*z := mul_pos hc hz
  have hq := Real.quadratic_le_exp_of_nonneg hx.le
  have ha : 0 < (c*z)^2/2 := by positivity
  have hle : (c*z)^2/2 ≤ Real.exp (c*z) := by nlinarith [sq_nonneg (c*z)]
  have hi : (Real.exp (c*z))⁻¹ ≤ ((c*z)^2/2)⁻¹ := inv_anti₀ ha hle
  rw [Real.exp_neg]
  calc C * (Real.exp (c*z))⁻¹ ≤ C * ((c*z)^2/2)⁻¹ := mul_le_mul_of_nonneg_left hi hC
    _ = 2*C/c^2 / z^2 := by field_simp

lemma tiltMax_half {n : Counts} {m : Marks} {s : Time} {h : ℝ} (hh : 0 < h) :
    tiltMax n m s (1/h) = max (lineScore n m 0 (initialWindow s) .output (h/2))
      (lineScore n m 0 (initialWindow s) .output (-(h/2))) := by
  have e : 1/(2*(1/h)) = h/2 := by field_simp
  simp only [tiltMax, e]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

/-- The tail of G_s at age s ≤ t from the `testExcess` tail at site 0. -/
lemma tilt_tail (hm : MarkedClocks α P N M) {s t : Time} (hs : s ≤ t) {v h K z R : ℝ}
    (hh : 0 < h) (he : P.real (testExcess N M v t h K z 0 0) ≤ R) :
    P.real {ω | z*K + (s:ℝ)*v < tilt N M s (1/h) ω} ≤ R := by
  refine (measureReal_mono ?_).trans (high_bound hm hs hh 0 he)
  intro ω hω
  change z*K + (s:ℝ)*v < tiltMax (N ω) (marks (M ω)) s (1/h) at hω
  rw [tiltMax_half hh] at hω
  change scores (N ω) ((marks ∘ M) ω) ∈ high s 0 h (z*K + (s:ℝ)*v)
  rcases lt_max_iff.mp hω with h1 | h2
  · exact .inl h1
  · exact .inr h2

/-- E G_s ≤ s v + 2 (1 + 2C/c²) K from exponential tails at thresholds z K, z ≥ 1. -/
lemma tilt_mean (hm : MarkedClocks α P N M) {s t : Time} (hs : s ≤ t) {v h K c C : ℝ}
    (hh : 0 < h) (hK : 0 < K) (hc : 0 < c) (hC : 0 ≤ C)
    (htail : ∀ z : ℝ, 1 ≤ z → P.real (testExcess N M v t h K z 0 0) ≤ C * Real.exp (-(c*z))) :
    ∫ ω, tilt N M s (1/h) ω ∂P ≤ (s:ℝ)*v + 2*(1 + 2*C/c^2)*K := by
  set L := 1 + 2*C/c^2 with hL
  have hL1 : 1 ≤ L := by have : 0 ≤ 2*C/c^2 := by positivity
                         linarith
  have hLsq : 2*C/c^2 ≤ L^2 := by nlinarith
  let G := tilt N M s (1/h)
  let Y : Ω → ℝ := fun ω => max (G ω - (s:ℝ)*v) 0
  have iG : Integrable G P := tilt_int hm s (1/h)
  have iD : Integrable (fun ω => G ω - (s:ℝ)*v) P := iG.sub (integrable_const _)
  have hY : AEMeasurable Y P := (iD.aestronglyMeasurable.aemeasurable).max aemeasurable_const
  have hKL : 0 < K*L := by positivity
  have hlay := Chord.layer_moment (μ := P) (Y := Y) hY (fun ω => le_max_right _ _)
    (p := 1) (by simp) hKL ?tails
  case tails =>
    intro r hr
    have hr0 : 0 < r := hKL.trans hr
    have hz : 1 ≤ r/K := by
      rw [le_div_iff₀ hK]; nlinarith
    have hsub : {ω | r < Y ω} ⊆ {ω | r/K*K + (s:ℝ)*v < G ω} := by
      intro ω hω
      change r < max (G ω - (s:ℝ)*v) 0 at hω
      change r/K*K + (s:ℝ)*v < G ω
      rw [div_mul_cancel₀ r hK.ne']
      rcases lt_max_iff.mp hω with h1 | h1
      · linarith
      · linarith
    have ht := (measureReal_mono hsub).trans (tilt_tail hm hs hh (htail (r/K) hz))
    have he := exp_sq hc hC (show 0 < r/K by positivity)
    have hrp : r^(-2:ℝ) = 1/r^2 := by
      rw [Real.rpow_neg hr0.le, one_div]; norm_cast
    rw [hrp]
    calc P.real {ω | r < Y ω} ≤ 2*C/c^2 / (r/K)^2 := ht.trans he
      _ = 2*C/c^2 * K^2 / r^2 := by field_simp
      _ ≤ L^2 * K^2 / r^2 := by gcongr
      _ = 1 * (K*L)^2 * (1/r^2) := by ring
  obtain ⟨iY, hEY⟩ := hlay
  have hmono : ∫ ω, (G ω - (s:ℝ)*v) ∂P ≤ ∫ ω, Y ω ∂P :=
    integral_mono iD iY (fun ω => le_max_left _ _)
  rw [integral_sub iG (integrable_const _)] at hmono
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  change ∫ ω, G ω ∂P ≤ _
  nlinarith

end TetrominoDeposition.Cell.FixedSecond
