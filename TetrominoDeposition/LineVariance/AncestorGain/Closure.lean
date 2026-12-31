/-
Le Chen. L:jar-price, T:line-variance. The first inequality of E:jar-price at M = 2.
-/
module

public import TetrominoDeposition.LineVariance.AncestorGain.Unions
public import TetrominoDeposition.LineVariance.AncestorGain.Limit

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.LineVariance.AncestorGain

open Graphical EveryJar SelectedSpacing

universe u

/-- The deterministic selection input acts on the same q-boxes as the
hinge identity. The ordinary event and its cap come from C12 alone. -/
theorem priceFromGaps : PriceFromGaps.{u} := by
  intro model hinge select spacing
  obtain ⟨C,D,hC,hD,control⟩ := spacing.1.2
  refine ⟨coefficient D,C,D,coefficient_pos hD,hC,hD,?_⟩
  intro T hT
  obtain ⟨_,_,m,hm,lists⟩ := control T hT
  refine ⟨m,hm,?_⟩
  intro μ _ Ω _ P _ N B h G r
  obtain ⟨hg,hfail⟩ := lists Ω P N h.1
  refine ⟨hg,hfail,?_⟩
  intro d hd hdt p
  obtain ⟨params,_,inputs⟩ := model.2 μ
  have good_ae := (inputs Ω P N B h).1
  obtain ⟨S,valid,chosen⟩ := select T hT d hd hdt p m
  obtain ⟨_,inside,hi,hl,_⟩ := (hinge μ Ω P N B h T d hd).2.2 p
  refine box_limit (P := P) (E := fun q => covered N B T (S q))
    (S := fun q => inserted N B T (S q))
    (X := fun q ω => (jarBoxGain (N ω) (B ω) T d p q : ℝ))
    (rate_nonneg hD params hT) (fun q => inserted_meas spacing.2.1 h hT (valid q))
    hi hl ?_ ?_ ?_
  · intro q
    apply union_lower spacing h hD params hT hm (valid q)
    filter_upwards [good_ae] with ω hw
    exact (chosen _ hw (B ω)).1 q
  · filter_upwards [good_ae] with ω hw htie
    have hc := (chosen _ hw (B ω)).2.1 htie.1 htie.2.1 htie.2.2
    filter_upwards [hc] with q hq
    obtain ⟨J,hJ,hrec⟩ := hq
    exact mem_iUnion.mpr ⟨⟨J,hJ⟩,hrec⟩
  · filter_upwards [good_ae,inside] with ω hw hin
    filter_upwards [hin] with q hq hsucc
    obtain ⟨J,hJ⟩ := mem_iUnion.mp hsucc
    have hgained := (chosen _ hw (B ω)).2.2 q J J.property hJ
    have hunit : (1 : ℤ) ≤ jarBoxGain (N ω) (B ω) T d p q := by
      rw [jarBoxGain,jarGain,inside_eq hq.2,le_sub_iff_add_le,add_comm]
      exact hgained
    exact_mod_cast hunit

end TetrominoDeposition.LineVariance.AncestorGain
