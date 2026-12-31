/-
Le Chen. T:width-limit. Changing the count for the spatial power averages. Book, Chapter 6.
-/
module

public import TetrominoDeposition.FiniteRing.WidthLimit.Basic
public import TetrominoDeposition.LineVariance.CenteredSearch
public import TetrominoDeposition.Ring.ComparisonClosure
public import TetrominoDeposition.Ring.UnitSpeed

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.FiniteRing.Limit

open Graphical LineVariance TetrominoDeposition.Ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {L : ℕ} [NeZero L]
  {Z : Ω → ℕ → Letter L} {K : Ω → ℕ}

omit [IsProbabilityMeasure P] in
lemma fixed_mem (_ha : Admissible L μ) (hz : IID P (letterLaw L μ) Z) (j q : ℕ) :
    MemLp (fun ω => avg q (height (Z ω) j)) 2 P := by
  refine (memLp_two_iff_integrable_sq (prefix_integrable hz j (avg q)).aestronglyMeasurable).mpr ?_
  exact prefix_integrable hz j (fun f => avg q f ^ 2)

lemma changing (ha : Admissible L μ) (hz : IID P (letterLaw L μ) Z) (j q : ℕ)
    (c : ℝ) (hk : HasLaw K (poissonMeasure (j : Time)) P) (hi : IndepFun K Z P)
    (h2 : MemLp (fun ω => avg q (height (Z ω) (K ω))) 2 P) :
    mse P (fun ω => avg q (height (Z ω) j)) c ≤
      2 * mse P (fun ω => avg q (height (Z ω) (K ω))) c := by
  have mr : Measurable (fun z : ℕ → Letter L => fun n => avg q (height z n)) := by
    have ma : Measurable (avg (L := L) q) := by unfold avg mean; fun_prop
    exact Measurable.of_eval fun n =>
      ma.comp ((TetrominoDeposition.Ring.height_meas L).comp
        (show Measurable (fun z : ℕ → Letter L => (n, z)) from
          measurable_const.prodMk measurable_id))
  have hm : ∀ᵐ ω ∂P, Monotone (fun n => avg q (height (Z ω) n)) := by
    filter_upwards [hz.fits_ae ha] with ω hw
    refine monotone_nat_of_le_succ fun n => ?_
    have h := hw (n + 1)
    rw [List.range_succ, List.map_append, List.map_singleton] at h
    rw [G2.height_succ]
    unfold avg mean
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg L)
    exact pow_le_pow_left₀ (run_grows (hw n) 0 x) (launch_grows (fits_snoc h).2 _ x) q
  exact ((countComparison j Ω P K hk).2.2 (fun ω n => avg q (height (Z ω) n))
    (hi.comp measurable_id mr) hm (fixed_mem ha hz j q) h2).1 c

end TetrominoDeposition.FiniteRing.Limit
