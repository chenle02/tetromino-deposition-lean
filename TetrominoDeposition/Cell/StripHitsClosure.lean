/-
Le Chen. Expected visits and hits under the parent flags. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripHitsVisits
public import TetrominoDeposition.Cell.StripHitsExpectation

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord

open StripHits

/-- Actual marked hits suffice even when the parent is charged in full. -/
theorem stripHits : StripHits.{v} := by
  intro Ω _ P _ p n K A C π hA hC _ U F E M L Y hu hp h hg
  have hh (a i) : NullMeasurableSet (U ∩ F a ∩ stripHit K (E a i) (M a i)) P :=
    (hu.inter (h a).1).inter (hit_event ((h a).2.2.2 i))
  refine ⟨hh, visit_bound hA hC hu hp (fun a => (h a).1)
    (fun a i k hk => ((h a).2.2.2 i k hk).1) ?_, hit_bound hA hC hu hp hh ?_ ?_⟩
  · filter_upwards [hg] with ω hω hw
    obtain ⟨ℓ, ht, hc⟩ := hω hw
    exact ⟨ℓ, ht, fun a => (hc a).1⟩
  · filter_upwards [hg] with ω hω hw
    obtain ⟨ℓ, ht, hc⟩ := hω hw
    exact ⟨ℓ, ht, fun a => (hc a).2⟩
  · exact fun a => ⟨(h a).2.1, (h a).2.2.1⟩

end TetrominoDeposition.Cell
