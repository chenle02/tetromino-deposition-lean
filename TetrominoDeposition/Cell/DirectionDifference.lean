module

public import TetrominoDeposition.Cell.DirectionSwap
public import TetrominoDeposition.Cell.BlockFields

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {t : Time} {h K u : ℝ} {y : ℤ}

def gain (N : Ω → Counts) (M : Ω → Bits) (t : Time) (h : ℝ) (y : ℤ) (ω : Ω) :=
  height (N ω) (marks (M ω)) t h y - height (N ω) (marks (M ω)) t 0 y

lemma gain_mean (hp : MarkedClocks α P N M) (t : Time) (h : ℝ) (y : ℤ) :
    Integrable (gain N M t h y) P ∧
    (∫ ω, gain N M t h y ω ∂P) =
      (∫ ω, scoreFromZero N (marks ∘ M) .output h 0 t ω ∂P) + h*y -
        ∫ ω, scoreFromZero N (marks ∘ M) .output 0 0 t ω ∂P := by
  let f := fun u => scoreFromZero N (marks ∘ M) .output u y t
  have hi : Integrable (fun ω => f h ω + h*y) P :=
    (score_int hp y t h).add (integrable_const _)
  have hj : Integrable (f 0) P := score_int hp y t 0
  have e : gain N M t h y = fun ω => f h ω + h*y - f 0 ω := by
    funext ω
    rw [gain,ht_zero]
    rfl
  rw [e,integral_sub hi hj,integral_add (show Integrable (f h) P from score_int hp y t h)
    (integrable_const _)]
  refine ⟨hi.sub hj,?_⟩
  unfold f
  rw [(same_score (cell_inputs hp) .output h t y).integral_eq,
    (same_score (cell_inputs hp) .output 0 t y).integral_eq]
  simp

/-- Translation gives an exact first moment. The swapped-path comparison
gives its sign, so a one-sided Markov estimate suffices. -/
lemma diff_tail (hp : MarkedClocks α P N M) (t : Time) (ha : 0 < h*y)
    (hk : 0 < K) (hu : h*y ≤ u*K) :
    P.real {ω | K < diff (N ω) (marks (M ω)) t h y} ≤ u := by
  let f := fun ω => diff (N ω) (marks (M ω)) t h y
  obtain ⟨hi,he⟩ := gain_mean hp t h y
  obtain ⟨hj,hf⟩ := gain_mean hp t h 0
  have h₀ : 0 ≤ᵐ[P] f := (search_event hp.1).mono fun _ hw => diff_nonneg hw.1 _ t ha
  have hint : Integrable f P := hi.sub hj
  have heq : (∫ ω, f ω ∂P) = h*y := by
    change (∫ ω, gain N M t h y ω - gain N M t h 0 ω ∂P) = _
    rw [integral_sub hi hj,he,hf]
    push_cast
    ring
  have hbound := mul_meas_ge_le_integral_of_nonneg h₀ hint K
  rw [heq] at hbound
  apply le_trans (measureReal_mono (show {ω | K < f ω} ⊆ {ω | K ≤ f ω} from fun ω h => (show K < f ω from h).le))
  exact le_of_mul_le_mul_left (hbound.trans (hu.trans_eq (mul_comm _ _))) hk

end TetrominoDeposition.Cell.Direction
