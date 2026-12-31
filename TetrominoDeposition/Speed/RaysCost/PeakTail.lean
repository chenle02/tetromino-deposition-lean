/-
Le Chen. Exponential tails for the maximum on one output window. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysCost.Maxima
public import TetrominoDeposition.Ages.ChoiceExpMoment
public import TetrominoDeposition.Ages.TailMoment
public import TetrominoDeposition.Ages.SlabScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed.RaysCost

open Graphical Cell Ages Rays

universe v
variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u ν h T C c : ℝ}

lemma peak_tail (hb : Bounds X u ν h T C c) (hh : 0 < h) (hd : 0 < D X u T)
    {F : Finset ℤ} (hF : F.Nonempty) {m : ℝ}
    (hw : ∀ y ∈ F, m ≤ (y : ℝ) ∧ (y : ℝ) ≤ m + D X u T) (z : ℝ) (hz : 1 ≤ z) :
    X.law.real {ω | z < |peak X u T 0 F hF ω|} ≤ (C+C) * Real.exp (-c*z) := by
  obtain ⟨j,hj⟩ := hF
  have he : X.law.real {ω | X.score 0 T u j ω - T * X.speed u < -(z * D X u T)} =
      X.law.real {ω | X.score 0 T u 0 ω - T * X.speed u < -(z * D X u T)} := by
    have hm : MeasurableSet {s : ℝ | s - T * X.speed u < -(z * D X u T)} :=
      measurableSet_lt (measurable_id.sub measurable_const) measurable_const
    exact congrArg ENNReal.toReal ((X.score_law lineInput 0 T u j).measure_mem_eq hm)
  rw [add_mul]
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    (add_le_add (hb.1 m z hz) (he.trans_le (hb.2 z hz))))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [search_event X.clocks.1] with ω hω hs
  change z < |F.sup' ⟨j,hj⟩ (fun y => point X u T y ω)| at hs
  rcases lt_abs.mp hs with hs|hs
  · left
    obtain ⟨y,hy,heq⟩ := Finset.exists_mem_eq_sup' ⟨j,hj⟩ (fun i => point X u T i ω)
    obtain ⟨x,hx⟩ := Diagram.score_winner hω.1 hω.2 0 T u y
    rw [heq] at hs
    refine ⟨x,y,_,(hw y hy).1,(hw y hy).2,hx,?_⟩
    exact ((lt_div_iff₀ hd).mp hs).trans_le
      (le_add_of_nonneg_right (mul_nonneg (half_pos hh).le (abs_nonneg _)))
  · right
    have hj' := Finset.le_sup' (fun i => point X u T i ω) hj
    have hn := (div_lt_iff₀ hd).mp (hj'.trans_lt (by simpa only [neg_neg] using neg_lt_neg hs))
    rwa [neg_mul] at hn

lemma point_second (hb : Bounds X u ν h T C c) (hh : 0 < h)
    (hd : 0 < D X u T) (hc : 0 < c) :
    Integrable (fun ω => |point X u T 0 ω| ^ 2) X.law ∧
      (∫ ω, |point X u T 0 ω| ^ 2 ∂X.law) ≤ Diagram.tailMomentConstant c (C+C) ^ 2 := by
  have hw (y : ℤ) (hy : y ∈ ({0} : Finset ℤ)) : 0 ≤ (y:ℝ) ∧ (y:ℝ) ≤ 0 + D X u T := by
    simp [Finset.mem_singleton.mp hy, hd.le]
  have ht (z : ℝ) (hz : 1 ≤ z) :
      X.law.real {ω | z * 1 < |point X u T 0 ω|} ≤ (C+C) * Real.exp (-c*z) := by
    simpa only [mul_one, peak, readMax, Finset.sup'_singleton, point] using
      peak_tail hb hh hd (Finset.singleton_nonempty 0) hw z hz
  obtain ⟨_,hi,_,hm⟩ := Diagram.tail_moments (point_int X u T 0).abs.aemeasurable
    (Eventually.of_forall fun _ => abs_nonneg _) hc zero_lt_one ht
  exact ⟨hi, by simpa only [mul_one] using hm⟩

end TetrominoDeposition.Speed.RaysCost
