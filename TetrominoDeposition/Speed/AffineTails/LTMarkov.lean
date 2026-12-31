/-
Le Chen. Unit (iii) AffineTails lower tail: pointwise Markov probability bound
for the lower-threshold window test `wScoreR < -R` from the `NearbySpec`
first-moment bound (`hn`) on the suffix window, transferred through
`wScoreR_eq_winAffineScore` on the a.e. `good ∧ exactDepth` event.
-/

module

public import TetrominoDeposition.Speed.AffineTails.LTStopBasic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

lemma wScoreR_lt_markov {α : unitInterval} (hα : 0 < (α : ℝ))
    {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B) {C_N : ℝ} (hd : NearbySpec.{v} C_N)
    (u ν h : ℝ) (hh : 0 < h)
    (hvel : ∀ θ : ℝ, |θ| ≤ h → velocity P N (marks ∘ B) (u + θ) =
      velocity P N (marks ∘ B) u + ν * θ)
    {T : ℝ} (hT : (1 : ℝ) ≤ T) {c t : Time} (hct : c ≤ t)
    (hsT : ((t - c : Time) : ℝ) ≤ T) (i : ℤ) {R : ℝ} (hR : 0 < R) :
    P.real {ω | wScoreR P N B read u ν 0 i (wCT c t) ω < -R} ≤
      (C_N * horizonScale (affineMean P N B u) T) / R := by
  rw [wCT_eq hct]
  obtain ⟨hint, hval⟩ := suffix_abs_integral_le_of_hn hα hM C_N hd hh hvel hT hct hsT
    (θ := 0) (by rw [abs_zero]; exact hh.le) i
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := fun ω => |winAffineScore P N B u ν 0 i (⟨(c, t), hct⟩ : Window) ω|)
    (Filter.Eventually.of_forall (fun ω => abs_nonneg _)) hint.abs R
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω : S | wScoreR P N B read u ν 0 i (⟨(c, t), hct⟩ : Window) ω < -R} →
      ω ∈ {ω : S | R ≤ |winAffineScore P N B u ν 0 i (⟨(c, t), hct⟩ : Window) ω|} := by
    filter_upwards [search_event (cell_inputs hM).1] with ω hω hmem
    change wScoreR P N B read u ν 0 i (⟨(c, t), hct⟩ : Window) ω < -R at hmem
    rw [wScoreR_eq_winAffineScore hread_eq u ν 0 i _ ω hω.1 hω.2] at hmem
    linarith only [hmem, neg_abs_le (winAffineScore P N B u ν 0 i (⟨(c, t), hct⟩ : Window) ω)]
  have hP_le := real_le_of_ae_subset P hsub
  have hmul := mul_le_mul_of_nonneg_left hP_le hR.le
  apply (le_div_iff₀ hR).mpr
  nlinarith only [hmul, hmark, hval]

end AffineTails
end TetrominoDeposition.Speed
