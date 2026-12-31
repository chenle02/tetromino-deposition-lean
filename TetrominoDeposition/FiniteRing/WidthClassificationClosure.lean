/-
Le Chen. T:width-classification on both clocks. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WidthClassification.Fixed
public import TetrominoDeposition.FiniteRing.WidthClassification.Mix
public import TetrominoDeposition.FiniteRing.WidthClassification.Positive

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.FiniteRing

open Graphical TetrominoDeposition.Ring

lemma Width.linear {ι : Type} [Preorder ι] [NeBot (atTop : Filter ι)]
    {a t : ι → ℝ} {p c : ℝ} (hp : p = 0) (hc : 0 < c)
    (ht : Tendsto t atTop atTop) (he : ∀ x, a x = c * t x) :
    WidthCriterion a p := by
  have h : Tendsto a atTop atTop := (ht.const_mul_atTop hc).congr (fun x => (he x).symm)
  have hn : ¬ 0 < p := not_lt.mpr hp.le
  refine ⟨⟨?_,fun h' => (hn h').elim⟩,⟨?_,fun h' => (hn h').elim⟩⟩
  · rintro ⟨C,hC⟩
    obtain ⟨x,hx⟩ := (h.eventually (eventually_gt_atTop C)).exists
    exact (hx.not_ge ((le_abs_self _).trans (hC x))).elim
  · rintro ⟨z,hz⟩
    exact (not_tendsto_atTop_of_tendsto_nhds hz h).elim

theorem widthClassification.{u} : WidthClassification.{u} := by
  intro L _ μ _ ha p
  constructor
  · intro hz
    have hq : ∀ᵐ g ∂μ, ¬ Cell.interacting g := by
      rw [ae_iff]
      simpa only [not_not] using Width.null hz
    filter_upwards [hq] with g hg using (Width.pieces g hg).2
  intro Ω _ P _ Z hZ A
  by_cases hp : p = 0
  · have hf := Width.fixed ha hZ hp
    have hm := Width.mix ha hZ (fun n => (Width.fixed ha (stream_iid L μ) hp n).1)
    have hL : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by have := ha.1; omega)
    have hc : 0 < (1 - 1 / (L:ℝ)) * heightMoment μ 2 :=
      mul_pos (sub_pos.mpr ((div_lt_self (by norm_num) hL))) (Width.second_pos μ)
    refine ⟨?_,fun _ => hf,?_,fun _ => hm⟩
    · refine Width.linear hp (div_pos hc (by positivity : (0:ℝ) < L))
        tendsto_natCast_atTop_atTop (fun n => ?_)
      dsimp only [A]
      rw [(hf n).1]
      ring
    · intro N hn
      refine Width.linear hp hc (NNReal.tendsto_coe_atTop.mpr tendsto_id) (fun t => ?_)
      rw [hm t (N t) (hn t).1 (hn t).2.1 (hn t).2.2, id_eq]
      ring
  · obtain ⟨hf,ht⟩ := Width.positive ha (lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)) hZ
    exact ⟨hf,fun e => (hp e).elim, ht, fun e => (hp e).elim⟩

end TetrominoDeposition.FiniteRing
