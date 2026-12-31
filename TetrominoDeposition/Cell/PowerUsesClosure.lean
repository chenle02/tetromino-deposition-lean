/-
Le Chen. The two forms in which the smaller fluctuation power is used. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ChordSavingClosure
public import TetrominoDeposition.Cell.PowerSavingClosure
public import TetrominoDeposition.Cell.PowerUsesTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

namespace PowerUses

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The first absolute moment is at most the fourth norm. -/
lemma first_le {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → ℝ} (h : MemLp F 4 P) :
    (∫ ω, |F ω| ∂P) ≤ (eLpNorm F 4 P).toReal := by
  have hi : Integrable F P := h.integrable (by norm_num)
  refine le_trans (le_of_eq ?_) (ENNReal.toReal_mono h.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ENNReal) ≤ 4)))
  rw [eLpNorm_one_eq_lintegral_eNorm,← integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable]
  · rfl
  · exact hi.aestronglyMeasurable

/-- The mean absolute deviation of a score is at most twice the fourth norm
of its difference from any constant. -/
lemma fluct_le (X : Ages.Diagram Ω) (s u c : ℝ)
    (h : MemLp (fun ω => X.score 0 s u 0 ω - c) 4 X.law) :
    X.fluct s u ≤ 2 * (eLpNorm (fun ω => X.score 0 s u 0 ω - c) 4 X.law).toReal := by
  set F := fun ω => X.score 0 s u 0 ω - c with hF
  have hi : Integrable F X.law := h.integrable (by norm_num)
  have hs : ∀ ω, X.score 0 s u 0 ω = F ω + c := fun ω => by simp [hF]
  have hm : X.mean s u = (∫ ω, F ω ∂X.law) + c := by
    unfold Ages.Diagram.mean
    simp only [hs]
    rw [integral_add hi (integrable_const _)]; simp
  unfold Ages.Diagram.fluct
  calc
    _ = ∫ ω, |F ω - ∫ x, F x ∂X.law| ∂X.law := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [hs,hm]; congr 1; ring
    _ ≤ ∫ ω, (|F ω| + |∫ x, F x ∂X.law|) ∂X.law :=
      integral_mono (hi.sub (integrable_const _)).abs (hi.abs.add (integrable_const _))
        fun ω => abs_sub _ _
    _ = (∫ ω, |F ω| ∂X.law) + |∫ x, F x ∂X.law| := by
      rw [integral_add hi.abs (integrable_const _)]; simp
    _ ≤ _ := by linarith [abs_integral_le_integral_abs (f := F) (μ := X.law),first_le h]

end PowerUses

universe v

theorem PowerSaving.zero {α : unitInterval} (h : PowerSaving.{v} α) : ZeroSlopeSaving.{v} α := by
  obtain ⟨U,γ,C,hU,hγ,-,hC,hh⟩ := h
  exact ⟨γ,C,hγ,hC,fun Ω _ X hX s hs => hh Ω X hX s hs 0 (by simpa using hU.le) 0⟩

theorem PowerSaving.band {α : unitInterval} (h : PowerSaving.{v} α) : Ages.SavingBand.{v} α := by
  obtain ⟨U,γ,C,hU,hγ,hγ',hC,hh⟩ := h
  refine ⟨U,γ,2*C,1,hU,hγ,hγ',by positivity,le_rfl,fun Ω _ X hX s hs u hu => ?_⟩
  obtain ⟨hm,hb⟩ := hh Ω X hX s hs u hu 0
  refine (PowerUses.fluct_le X s u _ hm).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb zero_le_two

/-- E:power-saving at slope zero. -/
theorem zeroSlopeSaving (edge : EdgeChord.{v}) (α : unitInterval) (hα : 0 < (α : ℝ)) :
    ZeroSlopeSaving.{v} α :=
  (powerSavingSupply chordSaving edge α hα).zero

/-- E:power-saving on a band of slopes, for the first absolute deviation. -/
theorem savingBand (edge : EdgeChord.{v}) (α : unitInterval) (hα : 0 < (α : ℝ)) :
    Ages.SavingBand.{v} α :=
  (powerSavingSupply chordSaving edge α hα).band

theorem powerUsesSupply : PowerUsesSupply.{v} :=
  fun edge α hα => ⟨zeroSlopeSaving edge α hα,savingBand edge α hα⟩

end TetrominoDeposition.Cell
