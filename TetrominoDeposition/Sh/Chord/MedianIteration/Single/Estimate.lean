/-
Le Chen. P:sh-chord A4b. Cancel the exterior score in the strip pairing. Apply the one-strip
estimate with the event of a strict positive difference. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Single.Transfer
public import TetrominoDeposition.Cell.StripCancelFloor

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Marked

open Graphical Cell
open Cell.Chord (wholeRow inStrip rowLower rowLower_meas rowLower_mem takeRows pairing
  film_test select_meas strip_avoid_int strip_floor_abs strip_pair_zero strip_row_version
  strip_pair_sub stripDiff stripDiff_meas stripDiff_bound strip_visit_weight strip_residual)

namespace Single

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {μ : Measure Catalogue}
  [IsProbabilityMeasure μ] {G V J : Catalogue → ℝ} {B : ℝ}

/-- The event that the full score exceeds the floored avoiding score is a
measurable test of the records. This step is independent of the selector. -/
lemma estimate (ht : MeasurePreserving tape ρ μ) (hi : iIndepFun wholeRow μ)
    (hB : 0 ≤ B) (hg : Measurable G) (hl : MemLp G 2 μ)
    (hv : Measurable V) (hb : ∀ᵐ x ∂μ, |V x| ≤ 2*B) (hj : Measurable J)
    (W : ℕ) (i : ℤ) :
    let S := (inStrip W i)ᶜ
    let d := fun x => rowLower μ S G x - B
    let E := {x | J x < G x}
    (∀ᵐ f ∂ρ, d (tape f) ≤ J (tape f) ∧ J (tape f) ≤ max (d (tape f)) (G (tape f))) →
    (∀ᵐ p ∂ρ.prod ρ, J (takeRows S (tape p.1) (tape p.2)) = J (tape p.1)) →
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      |w * pairing μ G (stripDiff μ W V i)| ≤
        2*B*w * (∫ x in E, |stripDiff μ W V i x| ∂μ) +
        8*B * ∫ p : Catalogue × Catalogue,
          max (|G p.1 - G (takeRows S p.1 p.2)| - B) 0 ∂μ.prod μ := by
  intro S d E hbounded hsame
  have hd : Measurable d := (rowLower_meas μ S hg).sub measurable_const
  have hh : ∀ᵐ x ∂μ, d x ≤ J x ∧ J x ≤ max (d x) (G x) :=
    film_test ht ((measurableSet_le hd hj).inter (measurableSet_le hj (hd.max hg))) hbounded
  have hsame' : ∀ᵐ p ∂μ.prod μ, J (takeRows S p.1 p.2) = J p.1 :=
    film_test (ht.prod ht) (measurableSet_eq_fun (hj.comp (select_meas S))
      (hj.comp measurable_fst)) hsame
  have hJ : Integrable J μ := strip_avoid_int (B:=B) hj (hl.integrable one_le_two)
    ((rowLower_mem hi S hg hl).integrable one_le_two)
    (hh.mono fun _ h => strip_floor_abs h.1 h.2)
  have hz := strip_pair_zero (W:=W) (i:=i) hi hv hb hJ (strip_row_version hsame')
  have hs := strip_pair_sub (stripDiff_meas μ W hv i) (stripDiff_bound hi W hb i)
    (hl.integrable one_le_two) hJ hz
  refine strip_visit_weight hi hB hg hl hv hb (measurableSet_lt hj hg) hJ W i hs ?_
  filter_upwards [hh] with x hx
  refine strip_residual hx.1 hx.2 ?_
  exact fun h => le_antisymm hx.2 (max_le hx.1 (le_of_not_gt h))

end Single

end TetrominoDeposition.Sh.Link.Marked
