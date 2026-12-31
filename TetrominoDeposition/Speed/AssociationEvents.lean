/-
Le Chen. Threshold association of the physical incoming scores at two slopes, any output site
(A1b). From `Ages.Diagram.kernel_assoc` (KernelSupply: statement, proof), the spatial
translation of the Diagram score field, and the affine map between the Diagram score and
`scoreFromZero`. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.KernelAssociation
public import TetrominoDeposition.Ages.ScoreLaw
public import TetrominoDeposition.Speed.GradientSubadd

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Speed

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω]

/-- `kernel_assoc` at any output site y, by the common spatial translation. -/
lemma diagram_assoc_at (X : Ages.Diagram Ω) (p u v s t : ℝ) (y : ℤ) :
    X.law.real {ω | s < X.score 0 p u y ω} * X.law.real {ω | t < X.score 0 p v y ω} ≤
      X.law.real {ω | s < X.score 0 p u y ω ∧ t < X.score 0 p v y ω} := by
  let G : (ℝ → ℝ → ℤ → ℝ) → ℝ × ℝ := fun S => (S p u 0, S p v 0)
  have hG : Measurable G :=
    measurable_id.eval.eval.eval.prodMk measurable_id.eval.eval.eval
  have e := (X.score_field_law lineInput.{v} 0 y).comp hG
  have key : ∀ S : Set (ℝ × ℝ), MeasurableSet S →
      X.law.real ((fun ω => (X.score 0 p u y ω, X.score 0 p v y ω)) ⁻¹' S) =
        X.law.real ((fun ω => (X.score 0 p u 0 ω, X.score 0 p v 0 ω)) ⁻¹' S) := by
    intro S hS
    have := e.measure_mem_eq hS
    simp only [Function.comp_def, G, zero_add] at this
    simp only [measureReal_def, this]
  have m1 : MeasurableSet {q : ℝ × ℝ | s < q.1} := measurableSet_lt measurable_const measurable_fst
  have m2 : MeasurableSet {q : ℝ × ℝ | t < q.2} := measurableSet_lt measurable_const measurable_snd
  have k1 := key _ m1
  have k2 := key _ m2
  have k3 := key _ (m1.inter m2)
  simp only [preimage_setOf_eq, preimage_inter] at k1 k2 k3
  rw [k1, k2, show {ω | s < X.score 0 p u y ω ∧ t < X.score 0 p v y ω} =
    {ω | s < X.score 0 p u y ω} ∩ {ω | t < X.score 0 p v y ω} from rfl, k3]
  exact X.kernel_assoc lineInput.{v} p u v s t

/-- The Diagram score at sticky slope d·w over the sticky duration α t is an
increasing affine function of the physical score `scoreFromZero` at slope w. -/
lemma diagram_score_eq (X : Ages.Diagram Ω) (w : ℝ) (z : ℤ) (t : Time) (ω : Ω) :
    X.score 0 ((X.α : ℝ) * t) (X.d * w) z ω =
      X.d * scoreFromZero X.N (marks ∘ X.B) .output w z t ω - X.drift * ((X.α : ℝ) * t) := by
  have hd := X.d_pos
  have hs : X.slab 0 ((X.α : ℝ) * t) = initialWindow t := by
    apply Subtype.ext
    simp [Ages.Diagram.slab, Ages.Diagram.physical, moveWindow, initialWindow,
      mul_div_cancel_left₀ _ X.pos.ne']
  simp only [Ages.Diagram.score, scoreFromZero, hs, mul_div_cancel_left₀ _ hd.ne',
    Function.comp_apply]

/-- Threshold association of the physical scores at two slopes, any site. -/
lemma event_assoc {α : unitInterval} (hα : 0 < (α : ℝ)) {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits} (h : MarkedClocks α P N B)
    (u v s r : ℝ) (z : ℤ) (t : Time) :
    P.real {ω | s < scoreFromZero N (marks ∘ B) .output u z t ω} *
        P.real {ω | r < scoreFromZero N (marks ∘ B) .output v z t ω} ≤
      P.real {ω | s < scoreFromZero N (marks ∘ B) .output u z t ω ∧
        r < scoreFromZero N (marks ∘ B) .output v z t ω} := by
  let X : Ages.Diagram Ω := ⟨α, hα, P, inferInstance, N, B, h⟩
  have hd : 0 < X.d := X.d_pos
  set p := (α : ℝ) * t
  have ev : ∀ (a w : ℝ) (ω : Ω), a < scoreFromZero N (marks ∘ B) .output w z t ω ↔
      X.d * a - X.drift * p < X.score 0 p (X.d * w) z ω := by
    intro a w ω
    rw [diagram_score_eq X w z t ω]
    change _ ↔ _ < X.d * scoreFromZero N (marks ∘ B) .output w z t ω - X.drift * p
    constructor
    · intro h1; nlinarith
    · intro h1; by_contra h2; push Not at h2; nlinarith
  have := diagram_assoc_at X p (X.d * u) (X.d * v) (X.d * s - X.drift * p)
    (X.d * r - X.drift * p) z
  simp only [← ev] at this
  exact this

end TetrominoDeposition.Speed
