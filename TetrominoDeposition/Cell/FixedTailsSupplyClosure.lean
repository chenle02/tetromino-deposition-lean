/-
Le Chen. FixedTests and FixedTailBounds from the named inputs. An assembly
of fixedTestsFirst, fixedTestsSecond and fixedTailBridge.
-/
module

public import TetrominoDeposition.Cell.FixedTailsSupplyTarget
public import TetrominoDeposition.Cell.FixedTestsFirstClosure
public import TetrominoDeposition.Cell.FixedSecondClosure
public import TetrominoDeposition.Cell.FixedTailsClosure

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables

universe u

/-- The assembly, from the three statements. -/
theorem fixedTailsSupply_of (H₁ : FixedTestsFirst.{u}) (H₂ : FixedTestsSecond.{u})
    (HB : FixedTailBridge.{u}) : FixedTailsSupply.{u} := by
  intro α hα hm hc ha hl v B hv hB hinv hlim σ hσ
  have hT : FixedTests.{u} α B := by
    intro η hη
    obtain ⟨M₀, t₀, hM, hT⟩ := H₁ α hα hm hc v B hv hB hinv hlim η hη
    obtain ⟨K₀, t₁, hK, hDle⟩ := H₂ α hα hm hc ha hl v B hv hB hinv hlim σ hσ
    refine ⟨M₀ * K₀, max t₀ t₁, by nlinarith, ?_⟩
    intro Ω _ P _ N M hmc v' d t ht
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT Ω P N M hmc t (le_trans (le_max_left _ _) ht)
    have hle := hDle Ω P N M hmc t (le_trans (le_max_right _ _) ht)
    refine ⟨h1, h2, h3, M₀ * firstAllowance P N M (v 0) B t, by nlinarith, ?_, h5, ?_⟩
    · calc M₀ * firstAllowance P N M (v 0) B t ≤ M₀ * (K₀ * B t) :=
            mul_le_mul_of_nonneg_left hle (by linarith)
        _ = M₀ * K₀ * B t := by ring
    · show directionTests P N M (velocity P N (marks ∘ M) 0) t η (1 / B t) _
      rw [hv Ω P N M hmc]; exact h6
  exact ⟨hT, (HB α hα ha).2 v B hv hT⟩

/-- B05. -/
theorem fixedTailsSupply : FixedTailsSupply.{u} :=
  fixedTailsSupply_of fixedTestsFirst FixedSecond.fixedTestsSecond fixedTailBridge

end TetrominoDeposition.Cell
