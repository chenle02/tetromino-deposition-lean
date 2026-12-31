/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/Moment.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.Flat
public import TetrominoDeposition.Cell.FixedVarianceMoment
public import TetrominoDeposition.Sh.UprightInverse.Search.Bounds
public import TetrominoDeposition.Sh.AnchorLawsProof
public import TetrominoDeposition.Cell.PhysicalScaleRatioPenaltyAll

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical Cell.FixedVariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {v C c t₀ : ℝ} {b : ℝ → ℝ}

lemma site_second (hN : Clocks P N) (htail : TailBounds P N v b C c t₀)
    (hC : 0 < C) (hc : 0 < c) (t : Time) (ht : t₀ ≤ (t:ℝ)) (hb : 0 < b t)
    (hi : Integrable (field N t 0 0) P) :
    let Y := fun ω => field N t 0 0 ω - (t:ℝ)*v
    Integrable (fun ω => Y ω ^ 2) P ∧
      (∫ ω, Y ω ^ 2 ∂P) ≤ 2 * weight (2*C) c * b t ^ 2 := by
  intro Y
  refine second (hi.aemeasurable.sub aemeasurable_const) (by positivity) hc hb ?_
  intro z hz
  obtain ⟨hu,hl⟩ := htail t ht z hz
  have hu' := (hu {0} (by
    intro i hi j hj
    rw [mem_singleton_iff] at hi hj
    rw [hi,hj,sub_self,abs_zero]
    positivity))
  let U := {ω | inverseExcess (N ω) t {0} v (b t) z}
  let L := {ω | z * b t < (t:ℝ) * v - run (3/4) (N ω) full 0 0 t 0}
  let D := {ω | ¬ good (N ω)}
  have hd : P.real D = 0 :=
    Cell.PhysicalScaleRatio.real_not_good_eq_zero (Sh.Anchor.full_marked hN)
  have hsub : {ω | z * b t < |Y ω|} ⊆ (U ∪ L) ∪ D := by
    intro ω hω
    by_cases hg : good (N ω)
    · left
      change z * b t < |score (3/4) (N ω) full 0 (Cell.initialWindow t) .output 0 - (t:ℝ)*v| at hω
      rw [← run_eq_score hg, lt_abs] at hω
      rcases hω with h | h
      · obtain ⟨x,hx⟩ := run_attained hg t 0
        left
        refine ⟨0,bot_le,0,rfl,x,_,hx,?_⟩
        simp only [NNReal.coe_zero,sub_zero]
        exact h.trans_le (le_add_of_nonneg_right (by positivity))
      · right
        change z * b t < (t:ℝ)*v - _
        linarith
    · exact Or.inr hg
  have hb₁ := add_le_add hu' hl
  refine le_trans (measureReal_mono hsub) ((measureReal_union_le _ _).trans ?_)
  rw [hd,add_zero]
  exact (measureReal_union_le _ _).trans (hb₁.trans_eq (by ring))

end TetrominoDeposition.Sh.Upright.Inverse.Search
