/-
Le Chen. A gain at an integer tie, with a price interval for tilts. Book, Chapters 13 and 14.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.TieGainTarget
public import TetrominoDeposition.Cell.ScoreMGF

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {w : List Launch} {T : Time} {r m q : ℕ}
  {u b δ c M : ℝ} {i j y : ℤ} {e : Bool} {A D : List Letter}

/-- The exceptional index for entering the events may depend on the sample. -/
lemma payment_limit {A : Set Ω} {E : ℕ → Set Ω} {p : ℝ} (hp : 0 ≤ p)
    {f : ℕ → ℝ} {d : ℝ} (hf : Tendsto f atTop (𝓝 d))
    (he : ∀ᵐ ω ∂P, ω ∈ A → ∀ᶠ q : ℕ in atTop, ω ∈ E q)
    (hb : ∀ q, p * P.real (E q) ≤ f q) :
    p * P.real A ≤ d := by
  let K := fun n : ℕ => {ω | ∀ q ≥ n, ω ∈ E q}
  have hm : Monotone K := fun _ _ h _ g q hq => g q (h.trans hq)
  have ha : P.real A ≤ P.real (⋃ n, K n) := by
    apply real_event_le
    filter_upwards [he] with ω hω h
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hω h)
    exact mem_iUnion.mpr ⟨n,hn⟩
  have ht : Tendsto (fun n => P.real (K n)) atTop (𝓝 (P.real (⋃ n, K n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop (μ:=P) hm)
  refine (mul_le_mul_of_nonneg_left ha hp).trans
    (le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul ht) hf fun q => ?_)
  exact le_trans (mul_le_mul_of_nonneg_left
    (measureReal_mono fun _ h => h q le_rfl) hp) (hb q)

lemma price_indicator (g : Ω → ℝ) (hi : Integrable g P) (hn : ∀ ω, 0 ≤ g ω)
    (hd : 0 < δ) (E F : Set Ω) (he : ∀ ω ∈ E, ω ∉ F → δ ≤ g ω) :
    δ * P.real E ≤ (∫ ω, g ω ∂P) + δ * P.real F := by
  have ht := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hn) hi δ
  have hx : E ⊆ {ω | δ ≤ g ω} ∪ F := fun ω h =>
    or_iff_not_imp_right.mpr (he ω h)
  have hh := mul_le_mul_of_nonneg_left
    ((measureReal_mono (μ:=P) hx).trans (measureReal_union_le _ _)) hd.le
  rw [mul_add] at hh
  exact hh.trans (add_le_add ht le_rfl)

end Competition

end TetrominoDeposition.Cell
