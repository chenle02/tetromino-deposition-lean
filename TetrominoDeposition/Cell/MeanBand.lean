/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.ScoreCentered
public import TetrominoDeposition.Cell.MeetingTarget
public import TetrominoDeposition.Cell.ScoreMGF

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {T : Time} {u b c d r x K L J C : ℝ} {m n j : ℕ} {y : ℤ}

lemma fixed_order (h : MarkedClocks α P N B) :
    Priorities 0 P N B (fun _ _ => false) := by
  refine ⟨measurable_const,indepFun_const_right _ _,
    h.2.2.2.1.comp (fun _ _ => false) (fun _ => measurable_const),?_⟩
  intro j
  refine ⟨aemeasurable_const,?_⟩
  simp [Measure.map_const,bernoulliMeasure_zero]

lemma absolute_tail {X : Ω → ℝ} (hi : Integrable X P)
    (hr : 0 < r) (hx : (∫ ω, |X ω| ∂P) ≤ r * x) :
    P.real {ω | r < |X ω|} ≤ x := by
  have he := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hi.abs r
  exact le_of_mul_le_mul_left (le_trans (mul_le_mul_of_nonneg_left
    (measureReal_mono fun ω (hw : r < |X ω|) => hw.le) hr.le) (he.trans hx)) hr

lemma mean_band (h : MarkedClocks α P N B) (T : Time) (u : ℝ) (hK : 0 < K) :
    let L := scoreMAD P N B T u
    let H := fun ω => ((N ω,B ω),fun _ : ℤ × ℕ => false)
    ∃ a : ℝ, P.real {ω | lineValue u (H ω) T 0 ∉ Icc a (a+2*K*(1+L))} ≤ 1/K := by
  intro L H
  let X := scoreFromZero N (marks ∘ B) .output u 0 T
  let e := ∫ ω, X ω ∂P
  have hi : Integrable (fun ω => X ω-e) P := (score_int h T 0 u).sub (integrable_const e)
  have hL : 0 ≤ L := mad_nonneg _ _ _ _ _
  have hs := absolute_tail hi (show 0 < K*(1+L) by positivity) (x:=1/K)
    (by change L ≤ _; field_simp; linarith)
  refine ⟨e-K*(1+L),(real_event_le ?_).trans hs⟩
  filter_upwards [search_event h.1] with ω hn
  intro hm
  have he : lineValue u (H ω) T 0 = X ω := by
    simpa only [Int.cast_zero,mul_zero,sub_zero] using! affine_height hn.1 (marks (B ω)) T 0 u
  change K*(1+L) < |X ω-e|
  by_contra! hw
  apply hm
  rw [he]
  exact ⟨by linarith [(abs_le.mp hw).1],by linarith [(abs_le.mp hw).2]⟩

end Competition

end TetrominoDeposition.Cell
