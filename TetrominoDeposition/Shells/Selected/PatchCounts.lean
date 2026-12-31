/-
Le Chen. Prefix replacement for the total count at each site. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchRegular

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Graphical (Counts Time regular ring)

/-- A prefix includes the launch at its right endpoint. -/
def patchCounts (n m : Counts) (b : ℤ → Time) : Counts :=
  fun i t => if t ≤ b i then m i t else m i (b i) + (n i t - n i (b i))

variable {n m : Counts} {b : ℤ → Time} {i : ℤ} {t : Time}

lemma patchCounts_mono (hn : regular n) (hm : regular m) (b : ℤ → Time) (i : ℤ) :
    Monotone (patchCounts n m b i) := by
  intro s t hst
  unfold patchCounts
  by_cases ht : t ≤ b i
  · rw [ite_eq_left ht,ite_eq_left (hst.trans ht)]
    exact (hm i).2.1 hst
  rw [ite_eq_right ht]
  split
  · rename_i hs
    exact ((hm i).2.1 hs).trans (Nat.le_add_right _ _)
  exact Nat.add_le_add_left (Nat.sub_le_sub_right ((hn i).2.1 hst) _) _

lemma patchCounts_right (hn : regular n) (hm : regular m) (b : ℤ → Time) (i : ℤ) (t : Time) :
    ∀ᶠ r in 𝓝[>] t, patchCounts n m b i r = patchCounts n m b i t := by
  rcases lt_trichotomy t (b i) with h|h|h
  · filter_upwards [Ioo_mem_nhdsGT h,patch_right_const hm i t] with r hr he
    rw [patchCounts,patchCounts,ite_eq_left hr.2.le,ite_eq_left h.le,he]
  · subst t
    filter_upwards [self_mem_nhdsWithin,patch_right_const hn i (b i)] with r hr he
    have hlt : b i < r := hr
    rw [patchCounts,patchCounts,ite_eq_right hlt.not_ge,ite_eq_left le_rfl,
      he,Nat.sub_self,add_zero]
  · filter_upwards [self_mem_nhdsWithin,patch_right_const hn i t] with r hr he
    have hlt : t < r := hr
    rw [patchCounts,patchCounts,ite_eq_right (h.trans hlt).not_ge,ite_eq_right h.not_ge,he]

lemma patchCounts_left (hn : regular n) (hm : regular m) (b : ℤ → Time) (i : ℤ)
    (ht : 0 < t) :
    leftLim (patchCounts n m b i) t =
      if t ≤ b i then leftLim (m i) t
      else m i (b i) + (leftLim (n i) t - n i (b i)) := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  apply leftLim_eq_of_tendsto
  rw [nhds_discrete,tendsto_pure]
  rcases le_or_gt t (b i) with h|h
  · filter_upwards [self_mem_nhdsWithin,patch_left_const hm i t] with r hr he
    have hlt : r < t := hr
    rw [patchCounts,ite_eq_left (hlt.le.trans h),ite_eq_left h,he]
  filter_upwards [Ioo_mem_nhdsLT h,patch_left_const hn i t] with r hr he
  rw [patchCounts,ite_eq_right hr.1.not_ge,ite_eq_right h.not_ge,he]

lemma patchCounts_ring (hn : regular n) (hm : regular m) (b : ℤ → Time) :
    ring (patchCounts n m b) i t ↔ if t ≤ b i then ring m i t else ring n i t := by
  by_cases ht : 0 < t
  · change 0 < t ∧ leftLim (patchCounts n m b i) t < patchCounts n m b i t ↔ _
    rw [patchCounts_left hn hm b i ht,patchCounts]
    split
    · rfl
    · rename_i hh
      have hl := (hn i).2.1.le_leftLim (lt_of_not_ge hh)
      rw [add_lt_add_iff_left,tsub_lt_tsub_iff_right hl]
      rfl
  simp [ring,ht]

end TetrominoDeposition.Shells.Selected
