/-
Le Chen. T:sh-order, I10f. Association for the full rate-one clock. Book, Chapters 16 and
20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalTarget
public import TetrominoDeposition.Cell.AssociationClosure
public import TetrominoDeposition.Cell.IncrementInserted
public import TetrominoDeposition.Cell.QuietCut
public import TetrominoDeposition.Mix.PathCount

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

open Cell.Competition (countsOf countsOf_field countsOf_meas insert_counts)

universe u

/-- Every insertion used by the marked-clock inequality induces an
addition on the original clock, outside the null set of collisions. -/
theorem associated : AssociatedClocks.{u} := by
  intro Ω _ P _ N hn ι _ up E hm he
  let X := fun ω => Cell.fieldOf (N ω) full
  let D := fun i => countsOf ⁻¹' E i
  have hD : ∀ i, MeasurableSet (D i) := fun i => countsOf_meas (hm i)
  have hadd : ∀ i, Cell.MonotoneByInsertion P 1 X up (D i) := by
    rintro i ⟨j,b⟩ _
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    filter_upwards [regular_ae hn, ae_all_iff.mpr (fun l => Cell.quiet_at hn l t.toNNReal)]
      with ω hω hq
    have ha : adds (N ω) (Cell.addLaunch j t.toNNReal (N ω)) :=
      ⟨hω,Cell.add_regular hω ht' hq j,fun _ _ h => (Cell.add_ring hω h.1).mpr (.inl h)⟩
    simp only [D,mem_preimage,X,insert_counts,countsOf_field hω]
    exact he i _ _ ha
  have key := (Cell.association 1 Ω P N (fun _ => full) (Mix.all_marked hn)).2 ι up D hD hadd
  have eq : ∀ i, P.real {ω | N ω ∈ E i} = P.real {ω | X ω ∈ D i} := by
    intro i
    apply measureReal_congr
    filter_upwards [regular_ae hn] with ω hω
    simp only [D,mem_preimage,X,countsOf_field hω]
  simp_rw [eq]
  refine key.trans_eq (measureReal_congr ?_)
  filter_upwards [regular_ae hn] with ω hω
  simp only [D,mem_preimage,countsOf_field hω]

end TetrominoDeposition.Sh.Upright.LocalBox
