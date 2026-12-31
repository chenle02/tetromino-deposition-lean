/-
Le Chen. P:sh-chord, one strict chord, step 1: the interval of slopes, proved. Statement
`Sh.Link.SlopeInterval`. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.SlopesMargin
public import TetrominoDeposition.Sh.SlopesScale

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Sh.Link

open Cell Cell.Chord Slope

theorem slopeWidth : SlopeWidth := by
  intro v hv a w ν _ hw hr hl W s e hs he S
  refine ⟨allowed_interval hv hw hs he,fun X hX => ?_,width_lower hv hw hs he,?_,
    fun _ h => width_scale hv hw hs he h,fun _ _ h h' => width_mono hv hw hs he h h',
    width_concave hv hw hs⟩
  · have b := end_bounds hv hw hs he hX
    have r := mul_le_mul_of_nonneg_right hr hs.le
    have l := mul_le_mul_of_nonneg_right hl hs.le
    exact abs_le.2 ⟨by linarith [b.1],by linarith [b.2]⟩
  · have b := width_upper hv hw hs he
    have r := mul_le_mul_of_nonneg_right hr hs.le
    have l := mul_le_mul_of_nonneg_right hl hs.le
    exact b.trans (by linarith)

theorem slopeScales : SlopeScales := by
  intro P hP v hv a w _ hw B S W s r hs hr
  have hf := envelope_controlled hP hv hw hs
  obtain ⟨h₁,h₂⟩ := root_exists hf hr
  refine ⟨?_,h₁,h₂,fun _ hx hx' => root_unique hf hr hx hx',
    scale_width_pos hP hv hw hs hr,fun _ hk => root_multiplier hf hr hk,
    fun _ hst => envelope_ratios hP hv hw hs hr hst,fun _ _ hk hq => root_tail hf hr hk hq⟩
  intro x k hx hk
  exact ⟨hf.lower _ hx,hf.mono _ _ hx (le_mul_of_one_le_left hx.le hk),hf.growth _ _ hx hk⟩

/-- **Step 1.** -/
theorem slopeInterval : SlopeInterval := ⟨Slope.slopeMargin,slopeWidth,slopeScales⟩

end TetrominoDeposition.Sh.Link
