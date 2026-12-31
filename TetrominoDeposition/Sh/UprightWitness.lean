/-
Le Chen. T:sh-order, I12c. Strict labels and ordinary witnesses at a positive cut. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Witness.Clipping

@[expose] public section
set_option autoImplicit false

namespace TetrominoDeposition.Sh

open Upright.Witness

universe u

theorem uprightWitness : UprightWitness.{u} := by
  intro U P
  refine ⟨?_,?_,?_⟩
  · intro d hq hp
    obtain ⟨b,hb⟩ := (at_cut U P hq hp).1
    exact ⟨⟨b,hb⟩,fun _ _ hl hr => apart U hq hb hl hr⟩
  · intro d hq hp
    obtain ⟨_,hb⟩ := (at_cut U P hq hp).1
    have ha := active hb
    exact ⟨price_weak P hq (depth_pos d) (near_depth U hq ha) (by norm_num),
      count_le d,(prefix_reach hq ha).trans (le_add_of_nonneg_right zero_le_one)⟩
  intro d hq hp K R h
  obtain ⟨he,hs⟩ := at_cut U P hq hp
  have hn := near_bounds U hq (active he.choose_spec) h
  exact ⟨price_weak P hq h.2.1 hn (by norm_num),two_witnesses U hq he (hs K R h),
    fun _ hL => cap_eq U P hq h hL⟩

end TetrominoDeposition.Sh
