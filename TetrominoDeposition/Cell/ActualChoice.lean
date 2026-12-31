/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ChoiceRank

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

variable {stay : Bool} {R : Bits} {h : Profile ℝ} {T : Time} {g : Mark}

open scoped Topology

/-- Predecessor values relative to the site that rings. -/
def beforeValues (n : Counts) (b : Bits) (s : Time) (h : Profile ℝ) (y : ℤ) (u : Time) :=
  fun c : ℤ => leftLim (fun t => flow realStep n (marks b) s h t (y+c)) u

lemma current_choice (hn : regular n) (hr : ring n y u) (hut : u ≤ T) :
    let p := (y,leftLim (n y) u)
    bestParents n b s T h stay R p =
      bestMove (b p) stay (R p) (beforeValues n b s h y u) := by
  dsimp only [bestParents]
  rw [(arrival_of_ring hn hr hut).2]
  rfl

lemma earlier_score (hn : good n) (hsr : s ≤ r) (hru : r < u) {z : ℝ}
    (hx : Answer realStep n (marks b) r (flow realStep n (marks b) s h r)
      (y+c) (Ioo r u) z) : beforeValues n b s h y u c = z := by
  have hne := nhdsLT_neBot_of_exists_lt ⟨r,hru⟩
  apply leftLim_eq_of_tendsto
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [open_window hn.1 (marks b) (y+c) r u,
    (lt_mem_nhds hru).filter_mono nhdsWithin_le_nhds] with t ht hrt
  exact (hx.agrees reads_real hn.1 (flow_solution reads_real hn (marks b) s h)
    hsr hrt.le ht).symm

end TetrominoDeposition.Cell
