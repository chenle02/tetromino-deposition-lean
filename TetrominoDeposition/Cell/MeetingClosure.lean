/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.MeetingNumbers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

theorem fixedMeeting : FixedMeeting.{v} := by
  intro α ha
  refine ⟨meetingConstant α,meetingConstant_pos ha,?_⟩
  intro β hβ Ω _ P _ N B R h hr H u r T k hk m hm a b η hb hη
  have hη' : 0 ≤ η := measureReal_nonneg.trans hη
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hc := mul_pos (rate_pos ha) hk'
  rcases lt_or_ge (matchRate α * k) (16*(1+b)) with hs|hs
  · exact measureReal_le_one.trans (small_rate_cost ha hk' hm hb hη' hs)
  let δ : unitInterval := ⟨16*(1+b)/(matchRate α*k),
    div_nonneg (by positivity) hc.le,(div_le_one hc).mpr hs⟩
  have he : (δ:ℝ) * matchRate α * k = 16*(1+b) := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ hc.ne'
  have hrt : r ≤ T := NNReal.coe_le_coe.mp (sub_nonneg.mp hk'.le)
  exact large_rate_cost ha hk' hm hb hη'
    (meeting_estimate h hr ha hβ hrt hb he.ge hη m)

end TetrominoDeposition.Cell
