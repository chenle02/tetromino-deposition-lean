/-
Le Chen. Inserting a point into one total count path. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchRegular

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Graphical (Counts Time regular ring)

/-- The additional point is included at its own time. -/
def addPoint (n : Counts) (j : ℤ) (u : Time) : Counts :=
  fun i t => n i t + if j = i ∧ u ≤ t then 1 else 0

variable {n : Counts} {i j : ℤ} {t u : Time}

lemma addPoint_mono (hn : regular n) (j : ℤ) (u : Time) (i : ℤ) :
    Monotone (addPoint n j u i) := by
  intro s t hst
  refine Nat.add_le_add ((hn i).2.1 hst) ?_
  split
  · rename_i h
    rw [ite_eq_left (show j = i ∧ u ≤ t from ⟨h.1,h.2.trans hst⟩)]
  exact Nat.zero_le _

lemma addPoint_right (hn : regular n) (j : ℤ) (u : Time) (i : ℤ) (t : Time) :
    ∀ᶠ r in 𝓝[>] t, addPoint n j u i r = addPoint n j u i t := by
  rcases le_or_gt u t with h|h
  · filter_upwards [self_mem_nhdsWithin,patch_right_const hn i t] with r hr he
    have hlt : t < r := hr
    simp only [addPoint,he,h,h.trans hlt.le]
  filter_upwards [Ioo_mem_nhdsGT h,patch_right_const hn i t] with r hr he
  simp only [addPoint,he,hr.2.not_ge,h.not_ge]

lemma addPoint_left (hn : regular n) (j : ℤ) (u : Time) (i : ℤ) (ht : 0 < t) :
    leftLim (addPoint n j u i) t =
      leftLim (n i) t + if j = i ∧ u < t then 1 else 0 := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  apply leftLim_eq_of_tendsto
  rw [nhds_discrete,tendsto_pure]
  rcases le_or_gt t u with h|h
  · filter_upwards [self_mem_nhdsWithin,patch_left_const hn i t] with r hr he
    have hlt : r < t := hr
    simp only [addPoint,he,(hlt.trans_le h).not_ge,h.not_gt]
  filter_upwards [Ioo_mem_nhdsLT h,patch_left_const hn i t] with r hr he
  simp only [addPoint,he,hr.1.le,h]

lemma addPoint_ring (hn : regular n) (j : ℤ) (hu : 0 < u) :
    ring (addPoint n j u) i t ↔ ring n i t ∨ (t = u ∧ i = j) := by
  by_cases ht : 0 < t
  · unfold ring
    rw [addPoint_left hn j u i ht,addPoint,and_iff_right ht,and_iff_right ht]
    rcases lt_trichotomy t u with h|h|h
    · simp [h.not_ge,h.le.not_gt,h.ne]
    · subst t
      by_cases he : i = j
      · subst i
        simpa using Nat.lt_succ_of_le ((hn j).2.1.leftLim_le (le_refl u))
      simp [he,Ne.symm he]
    simp [h.le,h,h.ne']
  have he : t ≠ u := fun he => ht (he.symm ▸ hu)
  simp [ring,ht,he]

end TetrominoDeposition.Shells.Selected
