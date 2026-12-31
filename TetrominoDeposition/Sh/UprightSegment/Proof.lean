/-
Le Chen. T:sh-order, I5, BarSegment. The summed tail and the scale by scale form. Book,
Chapter 20. Adapted from Sh/Tests/SegmentProof.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSegment.Engine
import TetrominoDeposition.Sh.Tests.SegmentProof

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.BarTest.Segment

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell Cell.SpatialTest

/-- **BarSegment**, from I1, the clause of I3b near zero and the spatial tests. -/
theorem _root_.TetrominoDeposition.Sh.Upright.barSegment (h : UprightGrowth.{u})
    (hz : Tilts.NearZero.{u}) (hs : BarSpatial.{u}) : BarSegment.{u} := by
  obtain ⟨D,hD,H⟩ := segment_engine h hz hs
  refine ⟨2*D,by positivity,?_,?_⟩
  · obtain ⟨C,c,hC,hc,hF⟩ := H (1/2) (by norm_num) (by norm_num)
    obtain ⟨K,d,hK,hd,hp⟩ := AnchorTest.sum_tests.{u} le_rfl hC hc hD
    refine ⟨K,d,hK,hd,?_⟩
    intro t r hr hrt i δ hδ hδ' Ω _ P _ N hn
    obtain ⟨F,_,hf⟩ := hF t r hr hrt i δ hδ hδ'
    obtain ⟨cov,prob⟩ := hf Ω P N hn
    exact hp Ω P _ (fun j => {ω | fieldOf (N ω) full ∈ F j}) δ r hδ hδ'
      (by exact_mod_cast hr) cov prob
  intro om hom hom1
  obtain ⟨C,c,hC,hc,hF⟩ := H (om/4) (by positivity) (by linarith)
  obtain ⟨K,d,hK,hd,hp⟩ := AnchorTest.fixed_power hC hc hD
  refine ⟨C+K,d,by linarith,hd,?_⟩
  intro t r hr hrt i δ hδ hδ' R
  obtain ⟨F,hl,hf⟩ := hF t r hr hrt i δ hδ hδ'
  have hR (j : ℕ) : 1 ≤ R j :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (by exact_mod_cast hr)
  have hck : C ≤ C+K := le_add_of_nonneg_right hK.le
  refine ⟨F,fun j => (hl j).mono (box_mono ?_ ?_),?_⟩
  · exact Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right hck (zero_le_one.trans (hR j)))
  · rw [sub_self,abs_zero,zero_add]
    exact mul_le_mul_of_nonneg_right hck (zero_le_one.trans (hR j))
  intro Ω _ P _ N hn
  obtain ⟨cov,pr⟩ := hf Ω P N hn
  refine ⟨cov,fun j => ?_⟩
  have he := hp δ (R j) r _ (1-om/4) hδ hδ' (hR j) r.coe_nonneg
    measureReal_le_one (by linarith) (pr j)
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact (show K ≤ C+K by linarith).trans (le_mul_of_one_le_right (by linarith)
    (Real.one_le_rpow (by linarith [hR j]) (by positivity)))

end TetrominoDeposition.Sh.Upright.BarTest.Segment
