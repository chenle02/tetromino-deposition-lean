/-
Le Chen. T:sh-order, P:sh-chord U3 (Chapter 20). The variance test from the two moment
statements, for each jar and each universe, with constants chosen before the clock
realization.
-/
module

public import TetrominoDeposition.Sh.ChordVariance.Secants
public import TetrominoDeposition.Sh.ChordVariance.Moments

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh

open Graphical LineVariance

universe w

namespace ChordVariance

/-- Choose a common pair before quantifying over the probability space.
Only speeds with an interior supporting slope and neither edge slope
will need the strict secant inequalities. -/
theorem uniform_pair (μ : Measure Mark) [IsProbabilityMeasure μ] (hμ : 0 < chordClock μ) :
    ∃ z ω : ℝ, ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      let g := chordSpeed μ P N B
      (∃ p : ℝ, -1 < p ∧ p < 1 ∧ IsChordSlope g p) →
      ¬ IsChordSlope g 1 → ¬ IsChordSlope g (-1) → ChordSecants g z ω := by
  obtain ⟨S, mS, Q, hQ, N₀, B₀, h₀⟩ := inputs_exist.{0} μ
  let g := chordSpeed μ Q N₀ B₀
  have pick : ∃ z ω : ℝ, (∃ p : ℝ, -1 < p ∧ p < 1 ∧ IsChordSlope g p) →
      ¬ IsChordSlope g 1 → ¬ IsChordSlope g (-1) → ChordSecants g z ω := by
    by_cases hs : ∃ z ω : ℝ, ChordSecants g z ω
    · obtain ⟨z, ω, h⟩ := hs
      exact ⟨z, ω, fun _ _ _ => h⟩
    · exact ⟨1, 1/2, fun h hr hl =>
        False.elim (hs (secants (convex_speed hμ h₀) h hr hl))⟩
  obtain ⟨z, ω, hp⟩ := pick
  refine ⟨z, ω, ?_⟩
  intro Ω _ P _ N B h
  rw [same_speed h h₀]
  exact hp

/-- Increasing the common coefficient preserves the centered norm estimate. -/
theorem raise_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure Mark} {N : Ω → Counts} {B : Ω → Marks}
    {s u b b' : ℝ} {y : ℤ} {p : ℕ} (h : ChordNorm μ P N B p s u y b) (hle : b ≤ b') :
    ChordNorm μ P N B p s u y b' :=
  ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hle)⟩

end ChordVariance

open ChordVariance

/-- P:sh-chord U3. The only chord inputs are the strict-secant and
extreme-slope moment statements. -/
theorem chordVarianceTest : ChordStrict.{w} → ChordExtreme.{w} → ChordVarianceTest.{w} := by
  intro strict extreme μ _ hμ
  obtain ⟨z, ω, pair⟩ := uniform_pair.{w} μ hμ
  obtain ⟨γ, U, C, hγ, hγ', hU, hC, save⟩ := strict μ hμ z ω
  obtain ⟨A, hA, edge⟩ := extreme μ hμ
  let K := C^2 * chordClock μ ^ (1 - 2*γ)
  let D := max C (max K (shortCap μ))
  have hCD : C ≤ D := le_max_left _ _
  have hKD : K ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hSD : shortCap μ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨z, ω, γ, U, D, hγ, hγ', hU, hC.trans_le hCD, ?_⟩
  intro Ω _ P _ N B h inner large
  have hsec : ChordSecants (chordSpeed μ P N B) z ω := by
    obtain ⟨p, hp, hp', hs⟩ := inner
    apply pair Ω P N B h ⟨p, hp, hp', hs⟩
    · intro hr
      exact no_extreme_bound hμ h hA large
        (edge Ω P N B h (.inl ⟨hr, p, hp', hs⟩))
    · intro hl
      exact no_extreme_bound hμ h hA large
        (edge Ω P N B h (.inr ⟨hl, p, hp, hs⟩))
  have hsave := save Ω P N B h hsec
  refine ⟨hsec, ?_, ?_⟩
  · intro s hs u hu y
    have hs₀ : 0 < s := lt_of_lt_of_le zero_lt_one hs
    exact raise_bound (hsave s hs u hu y) (mul_le_mul_of_nonneg_right hCD (by positivity))
  intro t ht
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  rcases le_total 1 (chordClock μ * (t : ℝ)) with hs | hs
  · have hv := physical (p := 4) (r := 1/2-γ) (by norm_num) hμ h hC t hs
      (hsave _ hs 0 (by rw [abs_zero]; exact hU.le) 0)
    rw [show 1/2 - γ + (1/2 - γ) = 1 - 2*γ by ring] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right hKD (by positivity))
  · have hpow : 1 ≤ (t : ℝ) ^ (1 - 2*γ) := Real.one_le_rpow ht' (by linarith)
    exact (short_time hμ h t hs).trans
      (hSD.trans (le_mul_of_one_le_right (hC.le.trans hCD) hpow))

end TetrominoDeposition.Sh
