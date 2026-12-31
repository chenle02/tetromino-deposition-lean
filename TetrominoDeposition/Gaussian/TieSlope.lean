/-
Le Chen. A bounded difference quotient for two competing offers, including ties. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Gaussian.SmoothMean
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

abbrev TieNoise := (ℤ → ℝ) × ℝ

def perturbed (I : Finset ℤ) (hI : I.Nonempty) (z : ℤ → ℝ) (g : TieNoise) :=
  I.sup' hI fun i => z i + g.1 i

def rightWin (I : Finset ℤ) (hI : I.Nonempty) (z : ℤ → ℝ) (c : ℝ) :=
  {g : TieNoise | perturbed I hI z g ≤ c + g.2}

def slopeMax (h a b : ℝ) := (max a (b+h) - max a b) / h

variable {h : ℝ} {I : Finset ℤ} {Ω : Type*} [MeasurableSpace Ω]

lemma perturbed_meas (hI : I.Nonempty) (z : Ω → ℤ → ℝ) (g : Ω → TieNoise)
    (hz : ∀ i, Measurable (fun w => z w i)) (hg : Measurable g) :
    Measurable (fun w => perturbed I hI (z w) (g w)) := by
  have hm := Finset.measurable_sup' hI
    (f := fun i w => z w i + (g w).1 i)
    (fun i _ => (hz i).add ((measurable_pi_apply i).comp hg.fst))
  simpa only [show (I.sup' hI fun i w => z w i + (g w).1 i) =
    (fun w => perturbed I hI (z w) (g w)) by
      funext w; exact Finset.sup'_apply _ _ _] using hm

lemma slopeMax_meas {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) (h : ℝ) :
    Measurable (fun w => slopeMax h (a w) (b w)) :=
  ((ha.max (hb.add measurable_const)).sub (ha.max hb)).div_const h

lemma slopeMax_bounds (hh : 0 < h) (a b : ℝ) :
    0 ≤ slopeMax h a b ∧ slopeMax h a b ≤ 1 := by
  unfold slopeMax
  refine ⟨div_nonneg (sub_nonneg.mpr (max_le_max le_rfl (le_add_of_nonneg_right hh.le))) hh.le,
    (div_le_one hh).mpr ?_⟩
  rw [sub_le_iff_le_add,add_comm h (max a b)]
  exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right hh.le))
    (add_le_add_left (le_max_right _ _) _)

lemma slopeMax_sandwich (γ : Measure TieNoise) [IsProbabilityMeasure γ]
    (hh : 0 < h) (hI : I.Nonempty) (z : ℤ → ℝ) (c : ℝ) :
    let w := fun g => slopeMax h (perturbed I hI z g) (c + g.2)
    γ.real (rightWin I hI z c) ≤ (∫ g, w g ∂γ) ∧
    (∫ g, w g ∂γ) ≤ γ.real (rightWin I hI z (c+h)) := by
  let a := perturbed I hI z
  let w := fun g : TieNoise => slopeMax h (a g) (c + g.2)
  have ha : Measurable a :=
    perturbed_meas hI (fun _ => z) id (fun _ => measurable_const) measurable_id
  have m (b : ℝ) : MeasurableSet (rightWin I hI z b) :=
    measurableSet_le ha (measurable_const.add measurable_snd)
  have hw : Integrable w γ := by
    refine (integrable_const (1 : ℝ)).mono'
      (slopeMax_meas ha (measurable_const.add measurable_snd) h).aestronglyMeasurable ?_
    filter_upwards with g
    obtain ⟨hp,hu⟩ := slopeMax_bounds hh (a g) (c + g.2)
    rw [Real.norm_eq_abs,abs_of_nonneg hp]
    exact hu
  dsimp only
  rw [← integral_indicator_one (m c),← integral_indicator_one (m (c+h))]
  constructor
  · refine integral_mono ((integrable_const _).indicator (m c)) hw fun g => ?_
    by_cases hg : g ∈ rightWin I hI z c
    · change a g ≤ c + g.2 at hg
      rw [Set.indicator_of_mem (show g ∈ rightWin I hI z c from hg)]
      change 1 ≤ slopeMax h (a g) (c + g.2)
      rw [slopeMax,max_eq_right (hg.trans (le_add_of_nonneg_right hh.le)),max_eq_right hg,
        add_sub_cancel_left,div_self hh.ne']
    · rw [Set.indicator_of_notMem hg]
      exact (slopeMax_bounds hh _ _).1
  · refine integral_mono hw ((integrable_const _).indicator (m (c+h))) fun g => ?_
    by_cases hg : g ∈ rightWin I hI z (c+h)
    · rw [Set.indicator_of_mem hg]
      exact (slopeMax_bounds hh _ _).2
    · rw [Set.indicator_of_notMem hg]
      change ¬ a g ≤ c+h + g.2 at hg
      change slopeMax h (a g) (c + g.2) ≤ 0
      rw [slopeMax,max_eq_left (by linarith : c+g.2+h ≤ a g),
        max_eq_left (by linarith : c+g.2 ≤ a g),sub_self,zero_div]

end TetrominoDeposition.Gaussian
