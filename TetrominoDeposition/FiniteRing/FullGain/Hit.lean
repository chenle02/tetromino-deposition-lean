/-
Le Chen. L:full-gain. A launch misses the origin with probability 1 − w/L. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.FullGainTarget
import TetrominoDeposition.Landing.Geometry
import TetrominoDeposition.LineVariance.InsertionBounds.Data

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.FiniteRing.Gain

open Graphical TetrominoDeposition.Ring

def Hit {L : ℕ} (a : Letter L) : Prop :=
  ∃ j ∈ footprint a.2, a.1 + j = (0 : ZMod L)

lemma fit {L : ℕ} {μ : Measure Mark} [IsProbabilityMeasure μ] {p : Shape}
    (ha : Admissible L μ) (hs : OnlyShape μ p) : Landing.width (p,false) < L := by
  have hpos : ∀ᵐ g ∂μ, μ {g} ≠ 0 := ae_iff_of_countable.mpr fun _ h => h
  obtain ⟨g,hg⟩ := hpos.exists
  simpa only [Landing.width, hs g hg] using ha.2 g hg

lemma miss_prob {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
    (ha : Admissible L μ) {p : Shape} (hs : OnlyShape μ p) :
    (letterLaw L μ).real {a | ¬ Hit a} = 1 - (Landing.width (p,false) : ℝ) / L := by
  have hw := fit ha hs
  let A := (footprint (p,false)).image (fun j : ℤ => -(j : ZMod L))
  have hinj : InjOn (fun j : ℤ => -(j : ZMod L)) (footprint (p,false) : Set ℤ) := by
    intro i hi j hj he
    apply Landing.ring_separate (0 : ZMod L) hw hi hj
    simpa only [zero_add] using neg_injective he
  have hcard : A.card = Landing.width (p,false) :=
    (Finset.card_image_of_injOn hinj).trans (LineVariance.B2.sizes (p,false)).2.2.2
  have he : {a : Letter L | Hit a} =ᵐ[letterLaw L μ]
      (A : Set (ZMod L)) ×ˢ (univ : Set Mark) := by
    refine ae_iff_of_countable.mpr ?_
    rintro ⟨x,b⟩ hb
    have hb' : μ {b} ≠ 0 := by
      intro h
      exact hb (by rw [letterLaw, ← singleton_prod_singleton, Measure.prod_prod, h, mul_zero])
    have hf : footprint b = footprint (p,false) := by simp only [footprint, hs b hb']
    change (∃ j ∈ footprint b, x + j = (0 : ZMod L)) ↔ x ∈ A ∧ b ∈ (univ : Set Mark)
    rw [hf, and_iff_left (mem_univ b)]
    constructor
    · rintro ⟨j,hj,hx⟩
      exact Finset.mem_image.mpr ⟨j,hj,(eq_neg_iff_add_eq_zero.mpr hx).symm⟩
    · intro h
      obtain ⟨j,hj,hx⟩ := Finset.mem_image.mp h
      exact ⟨j,hj,eq_neg_iff_add_eq_zero.mp hx.symm⟩
  change (letterLaw L μ).real {a : Letter L | Hit a}ᶜ = _
  rw [probReal_compl_eq_one_sub (Set.to_countable _).measurableSet, measureReal_congr he,
    letterLaw, measureReal_prod_prod, probReal_univ, mul_one, measureReal_def, uniformOn_univ,
    Measure.count_apply_finset, hcard, ZMod.card, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

end TetrominoDeposition.FiniteRing.Gain
