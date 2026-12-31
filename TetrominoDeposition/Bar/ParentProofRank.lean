/-
Le Chen. T:sh-order, unit 4. Compare the row scores for a fixed profile. At an actual launch
the profile comes from the bar flow.
-/
module

public import TetrominoDeposition.Bar.ParentProofPaths
public import TetrominoDeposition.Cell.MoveTies

@[expose] public section
noncomputable section

set_option autoImplicit false

open Function Set Filter
open scoped Topology

namespace TetrominoDeposition.Bar.Parent

open Graphical Cell

private lemma score_shift {e : Bool} (f : Profile ℝ) {c : ℤ} (hc : c ∈ readers (cell e)) :
    moveScore ((1,e) : Mark) f c = moveScore (cell e) f c + 3 := by
  simp only [moveScore, weight_shift e c hc, Int.cast_add, Int.cast_ofNat]
  rw [add_comm (3 : ℝ), add_assoc]

/-- The constant added to all offers at one launch preserves both the
maximum's location and the ordering of its ties. -/
lemma ranked_shift {e pref dir : Bool} {f : Profile ℝ} {i : ℤ}
    (h : Ranked (cell e) f i pref dir) : Ranked ((1,e) : Mark) f i pref dir := by
  have hi : i ∈ readers ((1,e) : Mark) := by rw [same_readers]; exact h.1
  have cmp (c : ℤ) (hc : c ∈ readers ((1,e) : Mark)) :
      moveScore ((1,e) : Mark) f c ≤ moveScore ((1,e) : Mark) f i ∧
      (moveScore ((1,e) : Mark) f c = moveScore ((1,e) : Mark) f i → pref = false →
        (dir = true → c ≤ i) ∧ (dir = false → i ≤ c)) := by
    rw [same_readers] at hc
    rw [score_shift f hc, score_shift f h.1, add_le_add_iff_right, add_left_inj]
    exact h.2.2 c hc
  refine ⟨hi, ?_, cmp⟩
  have hj : 0 ∈ footprint ((1,e) : Mark) := by rw [same_output, (cell_data e).1]; simp
  obtain ⟨⟨c, hc, he⟩, hmax⟩ := real_row hj f
  exact le_antisymm (hmax (mem_image_of_mem _ hi)) (he.ge.trans (cmp c hc).1)

lemma legal (n : Counts) (b : Bits) (s T : Time) (h : Profile ℝ)
    (pref : Bool) (R : Bits) : Legal b (barParents n b s T h pref R) :=
  fun _ => best_legal _ _ _ _

variable {n : Counts} {b : Bits} {s r u T : Time} {h : Profile ℝ}
  {y c : ℤ} {pref : Bool} {R : Bits}

/-- Each child on the open interval gives the left limit of the original
bar flow, even when the lower cut is later than the start of that flow. -/
private lemma child_value (hn : good n) (hsr : s ≤ r) (hru : r < u) {z : ℝ}
    (hx : Answer realStep n (barMarks b) r (flow realStep n (barMarks b) s h r)
      (y+c) (Ioo r u) z) :
    leftLim (fun t => flow realStep n (barMarks b) s h t (y+c)) u = z := by
  have hne := nhdsLT_neBot_of_exists_lt ⟨r,hru⟩
  apply leftLim_eq_of_tendsto
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [open_window hn.1 (barMarks b) (y+c) r u,
    (lt_mem_nhds hru).filter_mono nhdsWithin_le_nhds] with t ht hrt
  exact (hx.agrees reads_real hn.1 (flow_solution reads_real hn (barMarks b) s h)
    hsr hrt.le ht).symm

lemma ranked_at_ring (hn : good n) (hsr : s ≤ r) (hru : r < u) (hut : u ≤ T)
    (hr : ring n y u) {f : Profile ℝ}
    (child : ∀ c ∈ readers (barMarks b (y, leftLim (n y) u)),
      Answer realStep n (barMarks b) r (flow realStep n (barMarks b) s h r)
        (y+c) (Ioo r u) (f c)) :
    let p := (y, leftLim (n y) u)
    Ranked (barMarks b p) f (barParents n b s T h pref R p) pref (R p) := by
  dsimp only [barParents, barMarks]
  rw [(arrival_of_ring hn.1 hr hut).2]
  apply ranked_shift
  apply move_ranked
  intro c hc
  exact child_value hn hsr hru (child c (by rw [barMarks, same_readers]; exact hc))

end TetrominoDeposition.Bar.Parent
