/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.MeanBand
public import TetrominoDeposition.Cell.BandConstants
public import TetrominoDeposition.Cell.MeetingClosure
public import TetrominoDeposition.Cell.AncestorWinner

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

lemma nearby_inputs.{v} (α : unitInterval) (ha : 0 < α) :
    ∃ d : ℝ, 0 < d ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
    ∀ (T : Time), 2 ≤ (T:ℝ) → ∀ (u : ℝ) (j : ℕ), 1 ≤ j →
      (j:ℝ)*(1+scoreMAD P N B T u)^2 ≤ d*(T:ℝ) →
      P.real {ω | ¬sameInput (N ω) (B ω) T j u} ≤ 1/4 := by
  obtain ⟨C,hC,hf⟩ := fixedMeeting.{v} α ha
  let K := 8*(C+1)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨bandCutoff K,by unfold bandCutoff; positivity,?_⟩
  intro Ω _ P _ N B h T ht u j hj hj'
  have hL := mad_nonneg P N B T u
  obtain ⟨a,hb⟩ := mean_band h T u hK
  have hm := hf 0 (Or.inl rfl) Ω P N B _ h (fixed_order h) u 0 T
    (by simp only [NNReal.coe_zero]; linarith) j hj a _ _ (by positivity) hb
  simp only [NNReal.coe_zero,sub_zero] at hm
  refine (real_event_le ?_).trans (hm.trans (enough_time (by linarith) hC rfl hL hj'))
  filter_upwards [search_event h.1] with ω hn
  intro hbad he
  exact hbad (same_of_meeting hn.1 bot_le he)

end Competition

end TetrominoDeposition.Cell
