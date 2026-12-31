/-
Le Chen. A translating column test detects the gain remaining near the anchor. Book, Chapter
6.
-/
module

public import TetrominoDeposition.Ring.NearProbe
public import TetrominoDeposition.Ring.TailCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L]

lemma gain_cap {a : Letter L} {w : List (Letter L)} (ha : Landing.width a.2 < L)
    (hw : Fits w) (f : Surface L) (x : ZMod L) :
    run w (launch f a) x - run w f x ≤ massHeight (launch f a) - massHeight f := by
  refine sub_le_iff_le_add'.mpr (run_compare hw _ _ _ (fun y => ?_) x)
  apply sub_le_iff_le_add'.mp
  rw [massHeight,massHeight,← Finset.sum_sub_distrib]
  exact Finset.single_le_sum (f := fun z => launch f a z - f z)
    (fun z _ => sub_nonneg.mpr (launch_grows ha f z)) (Finset.mem_univ y)

lemma far_cost (z : Stream L) (j i : ℕ) (hw : Fits ((List.range i).map (later (j+1) z)))
    (ha : Landing.width (z j).2 < L) (x : ZMod L) :
    (if x - (z j).1 ∈ neighborhood L i then 0
      else height z (j+1+i) x - height (eraseRank j z) (j+i) x) ≤
      insertionCost z j * risk z j i x := by
  have hz : height z (j+1) = launch (height z j) (z j) := by
    unfold height
    rw [List.range_succ,List.map_append,List.map_singleton,run_snoc]
  have hc : 0 ≤ insertionCost z j := by
    rw [insertionCost,hz]
    exact zero_le_one.trans (massHeight_launch (a := z j) ha _)
  have hu : 0 ≤ insertionCost z j * risk z j i x :=
    mul_nonneg hc (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  rw [height_insert,height_erase]
  split
  · exact hu
  next hfar =>
    apply le_of_not_gt
    intro hgt
    have hd := far_site_depth (a := z j) (k := threshold L i) ha hw hfar
      (sub_pos.mp (hu.trans_lt hgt))
    have hr : 1 ≤ risk z j i x := by
      apply (one_le_div (Real.exp_pos _)).mpr
      apply Real.exp_le_exp.mpr
      simpa only [slice,later,List.map_map,comp_def] using (Nat.cast_le (α := ℝ)).mpr hd
    refine hgt.not_ge (le_trans ?_ (le_mul_of_one_le_right hc hr))
    rw [insertionCost,hz]
    exact gain_cap ha hw _ x

lemma gain_test (z : Stream L) (j i : ℕ) (hw : Fits ((List.range i).map (later (j+1) z)))
    (ha : Landing.width (z j).2 < L) :
    let d := height z (j+1+i) - height (eraseRank j z) (j+i)
    (1 - (neighborhood L i).card / (L:ℝ)) * massHeight d - tailCost z j i ≤
      ∑ x, d x * probe (neighborhood L i) (z j).1 x := by
  intro d
  rw [sum_mul_probe]
  exact sub_le_sub_left (Finset.sum_le_sum fun x _ => far_cost z j i hw ha x) _

end TetrominoDeposition.Ring
