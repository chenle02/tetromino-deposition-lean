/-
Le Chen. The outside comparison and its two uses on a complete block. Book L:rc-late, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.LateLower.Low
public import TetrominoDeposition.Ring.LateLower.Drop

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

/-- Use 5I with both copies equal. The prefix and suffix are jointly
independent of the block. Measurability of the comparison on their
pair gives the independence used in the set integral. -/
lemma block_drop (hr : BlockReplace.{v}) (z : Option (ZMod L))
    {a w u : Ω → List (Letter L)} {A : ℝ} (hA : 0 < A) (c C : ℝ)
    (ma : Measurable a) (mw : Measurable w) (mu : Measurable u)
    (ha : ∀ᵐ ω ∂P, Fits (a ω)) (hw : ∀ᵐ ω ∂P, Fits (w ω)) (hu : ∀ᵐ ω ∂P, Fits (u ω))
    (ia : Integrable (fun ω => ((a ω).length : ℝ)) P)
    (iu : Integrable (fun ω => ((u ω).length : ℝ)) P)
    (hind : IndepFun (fun ω => (a ω,u ω)) w P) :
    let R := fun ω => flatRange (a ω)
    let D := fun ω => cost (w ω) c
    MemLp R 4 P → lpNorm R 4 P ≤ C*A → MemLp D 4 P → lpNorm D 4 P ≤ C*A →
    let X := fun ω => BlockReplace.height z (a ω) (w ω) (u ω)
    let E := w ⁻¹' lowWords L (c - (2*C+2)*A)
    (∫ ω in E, X ω ∂P) ≤ P.real E * ((∫ ω, X ω ∂P) - A) := by
  intro R D hR lR hD lD X E
  obtain ⟨mp,hpath,hgap⟩ := hr L z c
  let Q := fun ω => BlockReplace.proxy z c (a ω) (u ω)
  obtain ⟨iq,hg,lb,_⟩ := hgap Ω P a w w u (C*A) ma mw mw mu ha hw hw hu ia iu
    hR lR hD lD hD lD
  have indep : IndepFun w Q P := by
    simpa only [comp_def,id_eq,Q] using (hind.comp mp measurable_id).symm
  have ix : Integrable X P := by
    have hi : Integrable (X-Q) P := hg.integrable (by norm_num)
    simpa only [sub_add_cancel] using hi.add (show Integrable Q P from iq)
  have md := (to_countable (lowWords L (c - (2*C+2)*A))).measurableSet
  refine on_low hA mw md indep ix iq hg lb ?_
  filter_upwards [hw,hu] with ω hω hω'
  intro he
  exact (hpath (a ω) (w ω) (u ω) hω hω').2 _ (low_all he)

end TetrominoDeposition.Ring.Late
