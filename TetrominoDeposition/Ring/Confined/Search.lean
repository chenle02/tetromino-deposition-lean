/-
Le Chen. Match the two path descriptions on the sites actually visited. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Confined.Windows
public import TetrominoDeposition.Ring.Confined.Walk

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Confined

open Graphical Lift

variable {M : ℕ} [NeZero M] {m n : Counts} {r b : Cell.Bits}
  {s t : Time} {x y q : ℤ} {V : Set ℤ}

/-- A prescribed visited set lets us recurse on the total count alone.
The earlier cut may lie below s, in which case both descriptions stop. -/
lemma match_traces (hm : regular m) (hn : regular n)
    (agree : ∀ z ∈ V, SameSite M m r n b z) :
    traceRing ((word M m r t).drop (total (sites M m) s)) x y q V ↔
      traceLine n b s (Ioc s t) x y q V := by
  generalize hj : total (sites M m) t = j
  induction j using Nat.strong_induction_on generalizing t x q V with
  | _ j ih =>
    by_cases hx : x ∈ V
    case neg => exact ⟨fun h => (hx h.mem).elim,fun h => (hx h.mem).elim⟩
    have he := agree x hx
    rcases le_or_gt (total (sites M m) t) (total (sites M m) s) with h|h
    · have hw : (word M m r t).length ≤ total (sites M m) s := by
        simpa only [word,List.length_map,List.length_range] using h
      rw [List.drop_eq_nil_of_le hw,trace_nil,route_empty (no_launch hm he h)]
    obtain ⟨u,p,cut,i,hi⟩ := last_cut hm (lt_of_le_of_lt (Nat.zero_le _) h)
    have smaller : total (sites M m) p < j := by
      rw [← hj,cut.total_eq hm hi]
      exact Nat.lt_succ_self _
    rw [drop_last cut hm hi h]
    by_cases hit : i = (x : ZMod M)
    · have hl := last_in_interval cut hm he hi hit (after_start cut hm hi h)
      rw [trace_hit hit,route_hit hn hl]
      apply exists_congr
      intro c
      apply and_congr_right
      intro _
      apply exists_congr
      intro U
      apply and_congr_left
      intro ins
      have hu : ∀ z ∈ U, SameSite M m r n b z := by
        intro z hz
        apply agree z
        rw [ins]
        exact mem_insert_of_mem _ hz
      exact (ih _ smaller hu rfl).trans (prior_window cut hm hu).symm
    · rw [trace_skip hit,miss_window cut hm he hi hit]
      exact ih _ smaller agree rfl

end TetrominoDeposition.Ring.Confined
