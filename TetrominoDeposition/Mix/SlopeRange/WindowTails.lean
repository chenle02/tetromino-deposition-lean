/-
Uniform score tail on an arbitrary sticky window `slab a p` (duration `p`, starting time
`a`), around the common mean `X.mean p u`, with rate free of the fraction `α`. Follows from
`window_law` (distribution of a window score depends only on its duration) and the
site-`y` Chernoff bound `score_tail_at`.
-/
module

public import TetrominoDeposition.Mix.SlopeRange.ScoreTails
public import TetrominoDeposition.Cell.ComparisonLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Ages

lemma slab_eq_window {S : Type*} [MeasurableSpace S] (X : Diagram S) (a p : ℝ) :
    X.slab a p = ⟨(X.physical a, X.physical a + X.physical p), le_self_add⟩ := by
  apply Subtype.ext
  simp [Diagram.slab, moveWindow, initialWindow]

lemma score_slab_tail_at {S : Type*} [MeasurableSpace S] (X : Diagram S) {U u a p z : ℝ}
    (hU : 0 ≤ U) (hu : |u| ≤ U) (_ha : 0 ≤ a) (hp : 0 < p) (hz : 0 ≤ z) (y : ℤ) :
    X.law.real {ω | z < |X.score a p u y ω - X.mean p u|} ≤
      2 * Real.exp (-(1 / (4 * (1 + stickyGain U) ^ 2)) * min (z ^ 2 / p) z) := by
  let s : Time := X.physical a
  let T : Time := X.physical p
  have hwin : X.slab a p = ⟨(s, s + T), le_self_add⟩ := slab_eq_window X a p
  have hst0 : s ≤ s + T := le_self_add
  have hlaw := SpatialTest.window_law X.clocks hst0 y (u / X.d)
  have hTid : (s + T) - s = T := add_tsub_cancel_left s T
  rw [hTid] at hlaw
  let φ : ℝ → ℝ := fun r => X.d * r - X.drift * p
  have hφ : Measurable φ := by fun_prop
  have hcomp := hlaw.comp hφ
  have hleft : φ ∘ (fun ω => lineScore (X.N ω) (marks (X.B ω)) y ⟨(s, s + T), hst0⟩ .output (u / X.d)) =
      (fun ω => X.score a p u y ω) := by
    funext ω
    simp [← hwin, φ, Diagram.score]
  have hright : φ ∘ scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0 T =
      (fun ω => X.score 0 p u 0 ω) := by
    funext ω
    have hws : X.slab 0 p = initialWindow (X.physical p) := by
      apply Subtype.ext
      simp [Diagram.slab, moveWindow, initialWindow, Diagram.physical]
    have hTp : T = X.physical p := rfl
    simp [← hws, hTp, φ, scoreFromZero, Diagram.score, Function.comp_def]
  rw [hleft, hright] at hcomp
  let B : Set ℝ := {x | z < |x - X.mean p u|}
  have hB : MeasurableSet B := by
    unfold B
    measurability
  have hP : X.law.real {ω | z < |X.score a p u y ω - X.mean p u|} =
      X.law.real {ω | z < |X.score 0 p u 0 ω - X.mean p u|} := by
    exact congrArg ENNReal.toReal (hcomp.measure_mem_eq hB)
  rw [hP]
  exact score_tail_at X hU hu hp hz 0

end TetrominoDeposition.Mix
