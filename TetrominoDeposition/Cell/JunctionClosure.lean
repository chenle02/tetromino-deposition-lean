/-
Le Chen. The junction on a maximizing path. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JunctionPoint

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical Junction

universe v

theorem junction : Junction.{v} := by
  refine ⟨651,by norm_num,?_⟩
  have high : ∀ᶠ H : ℕ in atTop, 2040000 ≤ (H:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [high] with H hH
  intro α _ Ω _ P _ N M hm g a K ζ hK hz hz' h hk u ν hu hn T d ht hd S W F G
  have ho := range_order hH hK hz hz'
  have hv := cell_convex hm
  have he := cell_even hm
  have hh := last_law hm d T u
  have hi := hh.integrable_iff.mpr (Competition.score_int hm T 0 u)
  have hs : 0 < S := zero_lt_one.trans_le
    (root_exists (envelope_controlled ho.valid hv he hu ht) (le_refl 1)).1
  obtain ⟨hj,hb⟩ := expected hm ho ht hd hu hk hn
  refine ⟨hh,hi,budget P N M a u S d T,hj,hb,?_⟩
  filter_upwards [search_event hm.1] with ω hω
  refine ⟨?_,exists_split hω.1 hω.2 _ _ _ _,fun _ _ hw =>
    Junction.point P N M ω hω.1 hω.2 hv he hu (zero_lt_one.trans_le ht) hs hn hw⟩
  exact add_nonneg (add_nonneg (by positivity) (abs_nonneg _))
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

end TetrominoDeposition.Cell
