/-
Le Chen. Consecutive suffix durations and refinement of the maximal gap. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SuffixGrid
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Ages.Diagram

/-- Consecutive grid points, allowing a zero step at either boundary. -/
structure GridStep (G : Finset ℝ) (p q : ℝ) : Prop where
  left : p ∈ G
  right : q ∈ G
  le : p ≤ q
  gap : ∀ t ∈ G, p < t → q ≤ t

variable {r ε : ℝ}

/-- Every possible left endpoint lies just below one of finitely many
rationals. Those within the horizon eventually belong to every grid. -/
lemma gridStep_mesh (hr : 0 ≤ r) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p q, GridStep (suffixGrid r n) p q → q-p < ε := by
  let U := fun t : ℚ => Ioo ((t : ℝ)-ε) (t : ℝ)
  have hc : Icc 0 r ⊆ ⋃ t, U t := by
    intro p _
    obtain ⟨t,hpt,htp⟩ := exists_rat_btwn (lt_add_of_pos_right p hε)
    exact mem_iUnion.mpr ⟨t,sub_lt_iff_lt_add.mpr htp,hpt⟩
  obtain ⟨T,hT⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) hc
  have he : ∀ᶠ n in atTop, ∀ t ∈ T, (t : ℝ) ∈ Icc 0 r → (t : ℝ) ∈ suffixGrid r n := by
    refine (eventually_all_finset T).mpr fun t _ => ?_
    by_cases ht : (t : ℝ) ∈ Icc 0 r
    · obtain ⟨k,hk⟩ := rational_mem_suffixGrid ht
      filter_upwards [eventually_ge_atTop k] with n hn
      exact fun _ => suffixGrid_mono r hn hk
    · exact Eventually.of_forall fun _ h => (ht h).elim
  filter_upwards [he] with n hn p q hpq
  have hp := suffixGrid_bounds hr hpq.left
  obtain ⟨t,ht,ha,hb⟩ := mem_iUnion₂.mp (hT hp)
  have hqt : q ≤ (t : ℝ) := by
    rcases le_total (t : ℝ) r with h | h
    · exact hpq.gap t (hn t ht ⟨hp.1.trans hb.le,h⟩) hb
    · exact (suffixGrid_bounds hr hpq.right).2.trans h
  linarith only [hqt,ha]

end TetrominoDeposition.Ages.Diagram
