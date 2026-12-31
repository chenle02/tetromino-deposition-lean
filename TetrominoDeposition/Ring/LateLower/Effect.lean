/-
Le Chen. Effect of a complete block on a whole-window readout. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.LateLower.Comparison
public import TetrominoDeposition.Ring.LateLower.Split

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Late

open Graphical Lift Returns
attribute [local instance] Lift.wordSpace Lift.wordSingleton

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]

open Passages

/-- Apply the array bounds only to the prefix range and the middle
cost. The suffix can have any duration, including zero. -/
lemma effect (hr : BlockReplace.{v}) (hm : MarkedClocks α P N M)
    (hL : 3 ≤ L) (z : Option (ZMod L)) {A : ℝ} (hA : 0 < A) (c C : ℝ)
    {t x y u : Time} (htx : t ≤ x) (hxy : x ≤ y) (hyu : y ≤ u) :
    let W := window L N M
    let R := fun ω => flatRange (W t x ω)
    let D := fun ω => cost (W x y ω) c
    MemLp R 4 P → lpNorm R 4 P ≤ C*A → MemLp D 4 P → lpNorm D 4 P ≤ C*A →
    let X := output z N M t u
    let E := W x y ⁻¹' lowWords L (c - (2*C+2)*A)
    (∫ ω in E, X ω ∂P) ≤ P.real E * ((∫ ω, X ω ∂P) - A) := by
  intro W R D hR lR hD lD X E
  have fit (s r : Time) : ∀ᵐ ω ∂P, Fits (W s r ω) :=
    .of_forall (fun ω => window_fits hL (N ω) (M ω) s r)
  have hi := (three_words L hm htx hxy hyu).1
  have hd := block_drop hr z hA c C (slice_meas L hm t x) (slice_meas L hm x y)
    (slice_meas L hm y u) (fit t x) (fit x y) (fit y u)
    ((length_two L hm htx).integrable one_le_two) ((length_two L hm hyu).integrable one_le_two)
    hi hR lR hD lD
  have eq : X =ᵐ[P] fun ω => BlockReplace.height z (W t x ω) (W x y ω) (W y u ω) :=
    split_output hm z htx hxy hyu
  rw [integral_congr_ae (ae_restrict_of_ae (s := E) eq),integral_congr_ae eq]
  exact hd

end TetrominoDeposition.Ring.Late
