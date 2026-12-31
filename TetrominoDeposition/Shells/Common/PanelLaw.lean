/-
Le Chen. Ordinary inputs and independent tests on successive slabs. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.Target
public import TetrominoDeposition.Shells.Diameter.PowerRatios

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

/-- Ordinary hypotheses used to obtain a common launch before conditioning. -/
structure Supply (Ω : Type*) [MeasurableSpace Ω] where
  P : Measure Ω
  prob : IsProbabilityMeasure P
  f : Ω → AxisZ
  μ : Measure AxisZ
  probμ : IsProbabilityMeasure μ
  pres : MeasurePreserving f P μ
  reg : ∀ᵐ ω ∂P, RegularAxis (f ω) ∧ FiniteSearch (f ω)
  cut : ∀ X, RegularAxis X → Cutting X
  v : ℝ → ℝ
  speed : 0 ≤ v 0
  S : Scales
  physical : S.Physical v
  clocks : Diameter.ClockLaw μ
  gain : Diameter.ConfinedGain μ S (v 0)
  costs : Interior.Costs P f S v
  free : Free.Estimate μ S (v 0)
  uses : UseTransfer μ (v 0)

attribute [instance] Supply.prob Supply.probμ

open Diameter (Region)

lemma consecutive {μ : Measure AxisZ} (h : Diameter.ClockLaw μ)
    {u s : ℝ} (hs : 0 < s) {k : ℕ} {g : Fin k → AxisZ → ℝ}
    (hm : ∀ j, Measurable (g j))
    (hl : ∀ j : Fin k, (Region.mk (u+(j:ℕ)*s) (u+(j:ℕ)*s+s) univ).Local (g j)) :
    iIndepFun g μ := by
  let R (j : Fin k) := Region.mk (u+(j:ℕ)*s) (u+(j:ℕ)*s+s) univ
  have hle (i j : Fin k) (h : i < j) : (R i).hi ≤ (R j).lo := by
    dsimp only [R]
    rw [add_assoc,← add_one_mul,← Nat.cast_succ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hs.le)
  refine h.separate _ R (fun _ => lt_add_of_pos_right _ hs) ?_ g hm hl
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact Or.inl (hle i j hij)
  · exact Or.inr (Or.inl (hle j i hij))

end TetrominoDeposition.Shells.Common
