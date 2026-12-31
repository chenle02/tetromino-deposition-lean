/-
T:sh-order, P:sh-chord (Chapter 20), K3. Geometry and the physical clock, Chapter 4.
-/
module

public import TetrominoDeposition.Sh.Mirror.Target

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Mirror

open Graphical Cell Landing

/- Finite verification on the catalogue, including both contact rules. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma catalogue : ∀ g : Mark, mark (mark g) = g ∧ (mark g).2 = g.2 ∧
    width (mark g) = width g ∧
    piece (mark g).1 = (piece g.1).image (fun z => ((width g : ℤ) - 1 - z.1, z.2)) := by
  decide

lemma twice : Involutive mark := fun g => (catalogue g).1

def flipTag (p : ℤ × Mark) : ℤ × Mark := (anchor p.1 p.2, mark p.2)

lemma anchor_twice (a : ℤ) (g : Mark) : anchor (anchor a g) (mark g) = a := by
  unfold anchor
  rw [(catalogue g).2.2.1]
  omega

lemma flip_twice : Involutive flipTag := by
  rintro ⟨a,g⟩
  exact Prod.ext (anchor_twice a g) (twice g)

lemma mass (μ : Measure Mark) (g : Mark) :
    (μ.map mark).real {mark g} = μ.real {g} := by
  have h : mark ⁻¹' {mark g} = {g} := Set.ext fun _ => twice.injective.eq_iff
  rw [measureReal_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), h]
  rfl

lemma clock_eq (μ : Measure Mark) : chordClock (μ.map mark) = chordClock μ := by
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective mark twice.bijective) _ _ fun g => ?_
  change _ = (μ.map mark).real {mark g} *
    (width (mark g) * (((width (mark g) : ℝ) - 1) / 2 + chordEdge (mark g)))
  rw [mass, (catalogue g).2.2.1]
  rfl

end TetrominoDeposition.Sh.Mirror
