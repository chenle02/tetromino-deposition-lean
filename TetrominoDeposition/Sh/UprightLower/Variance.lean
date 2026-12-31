/- Le Chen. I6. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLower.VarianceLower
public import TetrominoDeposition.Sh.UprightLower.MeetingHalf
public import TetrominoDeposition.Sh.UprightLower.IdentityDiff

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright.Ties

/-- Use the same normalized field and common optimizer throughout. -/
theorem variance_of_price.{u} (h : PriceLower.{u}) : VarianceLower.{u} := by
  obtain ⟨a,ha,meet⟩ := meeting_half.{u}
  refine variance_lower identity h ha (le_refl 2) ?_
  intro Ω _ P _ N hN t ht
  exact ⟨score_memLp hN t 0, fun n hn =>
    ⟨abs_integral_le hN t n,meet Ω P N hN t ht n hn⟩⟩

end TetrominoDeposition.Sh.Upright.Ties
