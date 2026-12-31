/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Gains/Layer.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.Charge
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.Lift

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Gains

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical

universe u

/-- A countable cover suffices. Use measurable hulls at this fixed
cut, without any measurability requirement on the function below. -/
private lemma cover {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) (U : Set Ω) (V : ℕ → Set Ω)
    (h : ∀ᵐ ω ∂P, 0 < f ω → (ω ∈ U ∧ f ω ≤ 32) ∨
      ∃ m : ℕ, ω ∈ V m ∧ f ω ≤ 32 * 2^m) :
    (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) ≤
      32 * P U + 32 * ∑' m : ℕ, (2:ℝ≥0∞)^m * P (V m) := by
  let A := (toMeasurable P U).indicator (fun _ => (1:ℝ≥0∞))
  let B := fun m => (toMeasurable P (V m)).indicator (fun _ => (1:ℝ≥0∞))
  have ma : Measurable A := measurable_const.indicator (measurableSet_toMeasurable _ _)
  have mb (m : ℕ) : Measurable (fun ω => (2:ℝ≥0∞)^m * B m ω) :=
    measurable_const.mul (measurable_const.indicator (measurableSet_toMeasurable _ _))
  have mm : Measurable (fun ω => ∑' m : ℕ, (2:ℝ≥0∞)^m * B m ω) :=
    Measurable.tsum mb
  refine le_trans (b := ∫⁻ ω, 32 * A ω + 32 * ∑' m : ℕ, (2:ℝ≥0∞)^m * B m ω ∂P) ?_ ?_
  · refine lintegral_mono_ae ?_
    filter_upwards [h] with ω hw
    by_cases hh : 0 < f ω
    · rcases hw hh with ⟨hu,hu'⟩ | ⟨m,hv,hv'⟩
      · refine le_add_right (le_trans (ENNReal.ofReal_le_ofReal hu') ?_)
        simp only [A,indicator_of_mem (subset_toMeasurable P U hu),mul_one,ENNReal.ofReal_ofNat]
        exact le_rfl
      · refine le_add_left (le_trans (ENNReal.ofReal_le_ofReal hv') ?_)
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
        apply mul_le_mul_right
        refine le_trans ?_ (le_tsum (fun j => (2:ℝ≥0∞)^j * B j ω) m)
        rw [show B m ω = 1 from indicator_of_mem (subset_toMeasurable P _ hv) _, mul_one]
    · rw [ENNReal.ofReal_of_nonpos (not_lt.mp hh)]
      exact bot_le
  · rw [lintegral_add_left (show Measurable (fun ω => (32:ℝ≥0∞) * A ω) from
          measurable_const.mul ma),
      lintegral_const_mul _ ma, lintegral_const_mul _ mm,
      lintegral_tsum (fun m => (mb m).aemeasurable)]
    simp only [A,B,lintegral_const_mul _ (measurable_const.indicator
      (measurableSet_toMeasurable _ _)),lintegral_indicator (measurableSet_toMeasurable _ _),
      setLIntegral_const,one_mul,measure_toMeasurable,le_refl]

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

def failure (N : Ω → Counts) (t s : Time) (n : ℕ) (a : ℤ) (m : ℕ) (i : ℤ) : Set Ω :=
  {ω | jump (N ω) s i m ∧ atSite (N ω) t s n a (32*2^m) i}

lemma layer (hr : AnchorReader.{u}) (hv : Vacancy.{u}) (hc : Clocks P N) {t s : Time} (hst : s ≤ t)
    {n : ℕ} (hn : 1 ≤ n) (a : ℤ) :
    (∫⁻ ω, ENNReal.ofReal (gainAt (N ω) t s n a) ∂P) ≤
      32 * M t s n a 32 P N + 32 *
        ∑' m : ℕ, (2:ℝ≥0∞)^m * ∑' i : ℤ, P (failure N t s n a m i) := by
  let U := fun i : ℤ => {ω | atSite (N ω) t s n a 32 i}
  refine le_trans (cover P _ (⋃ i, U i) (fun m => ⋃ i, failure N t s n a m i) ?_) ?_
  · filter_upwards [hr.2 Ω P N hc] with ω hh hpos
    obtain ⟨hx,he⟩ := hh
    rcases charge hv hx he hst hn a hpos with ⟨hct,hle⟩ | ⟨m,i,hi,hj,hb⟩
    · obtain ⟨i,hi⟩ := (peak hx hst n a).1
      refine Or.inl ⟨mem_iUnion.mpr ⟨i,hct,?_⟩,hle⟩
      rw [hi]
      exact WithBot.coe_le_coe.mpr (sub_le_self _ (by norm_num))
    · exact Or.inr ⟨m,mem_iUnion.mpr ⟨i,hj,hi⟩,hb⟩
  · unfold M
    rw [count_sum hc hst]
    exact add_le_add (mul_le_mul_right (measure_iUnion_le _) _)
      (mul_le_mul_right (tsum_le_tsum fun _ => mul_le_mul_right (measure_iUnion_le _) _) _)

end TetrominoDeposition.Sh.UprightSpatial.Moments.Gains
