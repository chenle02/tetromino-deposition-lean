/-
Le Chen. T:line-variance, abstract summation in L:jar-price. Book, Chapter 13. The
expectation argument follows Cell/ExpectedPowers.lean, with the lattice weight removed before
integration.
-/
module

public import TetrominoDeposition.LineVariance.SummedGain.PriceSumTarget
import TetrominoDeposition.Cell.LatticePower

public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.LineVariance.SummedGain

open Cell.Competition

universe u

theorem integerPriceSum : IntegerPriceSum := by
  intro x
  refine ⟨fun a => remainder_nonneg a x, ?_⟩
  have h := lattice_power even_two le_rfl x
  unfold AtPower at h
  rw [show (x : ℝ) * (x + 1) = (x : ℝ) ^ 2 + x by ring]
  refine (h.div_const 2).congr_fun fun a => ?_
  rw [show curvature 2 a = 2 by unfold curvature; ring]
  ring

theorem priceSum : PriceSum.{u} := by
  have avg (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → ℝ) (hx : Difference P X) :
      HasSum (fun a : ℤ => price P X a - max (-(a : ℝ)) 0) (halfSquare P X) := by
    let R (a : ℤ) (ω : Ω) := remainderAt a (X ω)
    let f (ω : Ω) := (X ω ^ 2 + X ω) / 2
    have ix := hx.square.integrable (by norm_num)
    have ixx := (memLp_two_iff_integrable_sq hx.measurable.aestronglyMeasurable).mp hx.square
    have ih (a : ℤ) : Integrable (fun ω => max (X ω - (a : ℝ)) 0) P :=
      (ix.sub (integrable_const _)).sup (integrable_const _)
    have ir (a : ℤ) : Integrable (R a) P := by
      unfold R remainderAt
      by_cases ha : a < 0
      · simp only [ite_eq_left ha]
        exact ((ih a).sub (integrable_const _)).sub ix
      · simp only [ite_eq_right ha, sub_zero]
        exact (ih a).sub (integrable_const _)
    have point : ∀ᵐ ω ∂P, HasSum (fun a => R a ω) (f ω) := by
      filter_upwards [hx.integer] with ω hω
      obtain ⟨x,eq⟩ := hω
      unfold R f
      rw [eq, show (x : ℝ) ^ 2 + x = (x : ℝ) * (x + 1) by ring]
      exact (integerPriceSum x).2
    have hf : Integrable f P := (ixx.add ix).div_const _
    have total : Integrable (fun ω => ∑' a, R a ω) P :=
      hf.congr (point.mono fun _ h => h.tsum_eq.symm)
    have sum := hasSum_integral_of_dominated_convergence R
      (fun a => (ir a).aestronglyMeasurable)
      (fun a => hx.integer.mono fun ω ⟨x,eq⟩ => by
        unfold R
        rw [eq, Real.norm_of_nonneg ((integerPriceSum x).1 a)])
      (point.mono fun _ h => h.summable) total point
    have mean : (∫ ω, f ω ∂P) = halfSquare P X := by
      unfold f halfSquare
      rw [integral_div, integral_add ixx ix, hx.centered, add_zero]
    rw [mean] at sum
    refine sum.congr_fun fun a => ?_
    unfold R remainderAt price
    by_cases ha : a < 0
    · simp only [ite_eq_left ha]
      have ig : Integrable (fun ω => max (X ω - (a : ℝ)) 0 - max (-(a : ℝ)) 0) P :=
        (ih a).sub (integrable_const _)
      rw [integral_sub ig ix, hx.centered, sub_zero,
        integral_sub (ih a) (integrable_const _)]
      simp
    · simp only [ite_eq_right ha, sub_zero]
      rw [integral_sub (ih a) (integrable_const _)]
      simp
  have inc (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : Ω → ℝ) (hx : Difference P X) (hy : Difference P Y) :
      HasSum (fun a : ℤ => price P Y a - price P X a) (halfSquare P Y - halfSquare P X) := by
    refine ((avg Ω P Y hy).sub (avg Ω P X hx)).congr_fun fun a => ?_
    ring
  -- Restrict first. Only the level sets have to be measurable.
  have part (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → ℝ) (hx : Difference P X) (E : Set Ω) :
      HasSum (fun a : ℤ => P.real {ω | X ω = (a : ℝ) ∧ ω ∈ E}) (P.real E) := by
    let L (a : ℤ) := {ω | X ω = (a : ℝ)}
    have ml (a : ℤ) : MeasurableSet (L a) := measurableSet_eq_fun hx.measurable measurable_const
    have dis : Pairwise (Function.onFun Disjoint L) := by
      intro i j hij
      refine disjoint_left.mpr fun ω hi hj => hij ?_
      exact_mod_cast (show X ω = (i : ℝ) from hi).symm.trans (show X ω = (j : ℝ) from hj)
    have all : (⋃ a, L a) =ᵐ[P.restrict E] (univ : Set Ω) := by
      filter_upwards [ae_restrict_of_ae hx.integer] with ω hω
      obtain ⟨a,ha⟩ := hω
      exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion_of_mem a (show ω ∈ L a from ha)⟩
    have mass : (∑' a, P.restrict E (L a)) = P E := by
      rw [← measure_iUnion dis ml, measure_congr all, Measure.restrict_apply_univ]
    have hs := ENNReal.hasSum_toReal (mass ▸ measure_ne_top P E :
      (∑' a, P.restrict E (L a)) ≠ ∞)
    rw [← ENNReal.tsum_toReal_eq (fun a => measure_ne_top (P.restrict E) (L a)), mass] at hs
    refine hs.congr_fun fun a => ?_
    rw [Measure.restrict_apply (ml a)]
    rfl
  refine ⟨integerPriceSum, avg, inc, part, ?_⟩
  intro Ω _ P _ X Y hx hy E c bound
  exact hasSum_le bound ((part Ω P X hx E).mul_left c) (inc Ω P X Y hx hy)

end TetrominoDeposition.LineVariance.SummedGain
