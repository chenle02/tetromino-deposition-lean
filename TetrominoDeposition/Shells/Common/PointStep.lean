/-
Le Chen. The two orientations of a fresh launch, excluding absolute time zero. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PointDef

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)
open Insertion

open Selected (GoodHalf half_launch quiet_insert axis_extra)
open Cell (fieldOf storeField insertAt)

variable {X : AxisZ} {t : ℝ} {z : Tag}

private lemma point_swap (hx : RegularAxis X) : RegularAxis X.swap := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := hx
  exact ⟨m,n,c,b,hm,hn,rfl⟩

private lemma point_launch_swap (X : AxisZ) (s : ℝ) (w : Tag) :
    Launch X.swap (-s) w ↔ Launch X s w := by
  rcases lt_trichotomy s 0 with h|rfl|h
  · simp [Launch,h,h.not_gt]
  · simp [Launch,Graphical.ring]
  · simp [Launch,h,h.not_gt]

private lemma point_positive (hx : RegularAxis X) (ht : 0 < t) (hq : ∀ w, ¬ Launch X t w) :
    RegularAxis (pointStep t z X) ∧ ∀ s w,
      Launch (pointStep t z X) s w ↔ Launch X s w ∨ (s = t ∧ w = z) := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := hx
  have hx : GoodHalf (storeField (fieldOf n b)) := ⟨n,b,hn,rfl⟩
  have hy : GoodHalf (storeField (fieldOf m c)) := ⟨m,c,hm,rfl⟩
  obtain ⟨hh,hj⟩ := quiet_insert hx (Real.toNNReal_pos.mpr ht)
    (fun w h => hq w ((half_launch ht).mpr h)) z
  simp only [pointStep,pointHalf_skip (neg_nonpos.mpr ht.le),pointHalf_pos ht]
  refine ⟨hh.axis hy,fun s w => ?_⟩
  simpa only [and_true] using axis_extra (x := storeField (fieldOf n b))
    (y := storeField (insertAt z t.toNNReal (fieldOf n b)))
    (f := storeField (fieldOf m c)) (z := z) ht True
    (by simpa only [and_true] using hj) s w

private lemma point_nonzero (hx : RegularAxis X) (ht : t ≠ 0) (hq : ∀ w, ¬ Launch X t w) :
    RegularAxis (pointStep t z X) ∧ ∀ s w,
      Launch (pointStep t z X) s w ↔ Launch X s w ∨ (s = t ∧ w = z) := by
  rcases lt_or_gt_of_ne ht with hh|hh
  · obtain ⟨hy,h⟩ := point_positive (z := z) (point_swap hx) (neg_pos.mpr hh)
      (fun w hw => hq w ((point_launch_swap X t w).mp hw))
    have he : (pointStep t z X).swap = pointStep (-t) z X.swap := by simp [pointStep]
    rw [← he] at hy h
    refine ⟨point_swap hy,fun s w => ?_⟩
    simpa only [point_launch_swap,neg_inj] using h (-s) w
  · exact point_positive hx hh hq

lemma point_step (hx : RegularAxis X) (hq : ∀ w, ¬ Launch X t w) :
    RegularAxis (pointStep t z X) ∧ ∀ s w,
      Launch (pointStep t z X) s w ↔ Launch X s w ∨ (s ≠ 0 ∧ s = t ∧ w = z) := by
  by_cases ht : t = 0
  · subst t
    have he : pointStep 0 z X = X := by simp [pointStep,pointHalf_skip]
    rw [he]
    refine ⟨hx,fun s w => ?_⟩
    exact ⟨Or.inl,fun h => h.elim id fun hh => (hh.1 hh.2.1).elim⟩
  obtain ⟨hy,h⟩ := point_nonzero (z := z) hx ht hq
  refine ⟨hy,fun s w => (h s w).trans (or_congr Iff.rfl ?_)⟩
  exact ⟨fun h => ⟨fun hs => ht (h.1.symm.trans hs),h⟩,And.right⟩

end TetrominoDeposition.Shells.Common
