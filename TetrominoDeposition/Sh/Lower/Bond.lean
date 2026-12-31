/-
Le Chen. C2 of P:sh-contacts. The adjacent-anchor second moment from Q6, including age
zero. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Lower.IdentityScore
public import TetrominoDeposition.Sh.AnchorTestsTarget
public import TetrominoDeposition.Cell.FixedVarianceMoment

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh.Lower

open Graphical

universe u

/-- In the summed spatial tail take i = −1, d = b = 1 and x = z − 1.
The threshold and the scale d + x then both equal z. -/
lemma bond (hL : AnchorSpatial.{u}) :
    ∃ K : ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time,
        (∫ ω, (anchorScore N t 0 (-1) ω - anchorScore N t 0 0 ω)^2 ∂P) ≤ K := by
  obtain ⟨_,_,_,_,C,c,_,hC,hc,htail⟩ := hL
  refine ⟨2 * Cell.FixedVariance.weight C c * 1^2, ?_⟩
  intro Ω _ P _ N hN t
  have hm : AEMeasurable (fun ω => anchorScore N t 0 (-1) ω - anchorScore N t 0 0 ω) P :=
    (score_memLp hN t (-1)).aemeasurable.sub (score_memLp hN t 0).aemeasurable
  refine (Cell.FixedVariance.second hm hC hc zero_lt_one ?_).2
  intro z hz
  have h := htail t (-1) 1 le_rfl 1 (z-1) zero_lt_one le_rfl (sub_nonneg.mpr hz) Ω P N hN
  simp only [AnchorTest.spatialFailure, Nat.cast_one, neg_add_cancel,
    Real.one_rpow, mul_one, show (1:ℝ)+(z-1) = z by ring] at h
  rw [mul_one]
  refine (measureReal_mono ?_).trans h
  intro ω hω
  change z < |anchorScore N t 0 (-1) ω - anchorScore N t 0 0 ω| at hω
  rw [abs_sub_comm] at hω
  exact hω

end TetrominoDeposition.Sh.Lower
