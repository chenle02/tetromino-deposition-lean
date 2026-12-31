/-
Le Chen. Integer translates of the real centre preserve the score test. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.SpatialValid
public import TetrominoDeposition.Shells.ReaderTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Interior

variable {v a b r x y : ℝ} {X : AxisZ}

private lemma shift_success (d : ℤ) {p : History} (hp : Success v a b r x y X p) :
    Success v a b r x (y-d) (shiftAxis d X) (shiftPath d p) := by
  obtain ⟨hv,ha,hb,hc,hs⟩ := hp
  refine ⟨shift_valid hv d,ha,hb,?_,?_⟩
  · intro c hu
    change |((shiftPath d p).site c : ℝ) - (y-d)| ≤ r
    rw [shift_site,Int.cast_sub,sub_sub_sub_cancel_right]
    exact hc c hu
  · rw [History.centered,shift_reward]
    exact hs

lemma success_shift (d : ℤ) :
    (∃ p, Success v a b r x y (shiftAxis d X) p) ↔
      ∃ p, Success v a b r x (y+d) X p := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨shiftPath (-d) p,?_⟩
    simpa only [shift_inverse,Int.cast_neg,sub_neg_eq_add] using shift_success (-d) hp
  · rintro ⟨p,hp⟩
    refine ⟨shiftPath d p,?_⟩
    simpa only [add_sub_cancel_right] using shift_success d hp

end TetrominoDeposition.Shells.Transfers
