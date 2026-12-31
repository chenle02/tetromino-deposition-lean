/- Le Chen. X4b, Chapter 20. The spatial cutoff comes later. Each of the two terms is bounded
by L on an interval of length 2L. -/
module

public import TetrominoDeposition.Sh.Vacancy.SquareWindows.CapVersion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy

open Graphical Anchor

variable {D : Rows} {L : ℝ}

lemma cappedTerm_le (D : Rows) (L f b : ℝ) (j : ℤ) (m : Missing) :
    cappedTerm D L f b j m ≤ excess D b j m := by
  refine (min_le_right _ _).trans (max_le_max ?_ le_rfl)
  exact sub_le_sub_left (le_max_left _ _) _

lemma cappedGain_nonneg (hL : 0 ≤ L) (D : Rows) (a d : ℝ) (z : ℤ) (b : ℝ) :
    0 ≤ cappedGain D a d L z b := by
  unfold cappedGain
  split
  · exact add_nonneg (le_min hL (le_max_right _ _)) (le_min hL (le_max_right _ _))
  exact le_rfl

lemma cappedGain_le (D : Rows) (a d L : ℝ) (z : ℤ) (b : ℝ) :
    cappedGain D a d L z b ≤ gain D z b := by
  unfold cappedGain
  split
  next h =>
    rw [gain,ite_eq_left h.2]
    exact add_le_add (cappedTerm_le ..) (cappedTerm_le ..)
  exact gain_nn D z b

lemma cappedGain_window (hL : 0 ≤ L) (D : Rows) (a d : ℝ) (z : ℤ) (b : ℝ) :
    cappedGain D a d L z b ≤ (Icc (a-d-L) (a-d+L)).indicator (fun _ => 2*L) b := by
  unfold cappedGain
  split
  next h =>
    obtain ⟨lo,hi⟩ := abs_le.mp h.1
    rw [indicator_of_mem (show b ∈ Icc (a-d-L) (a-d+L) from ⟨by linarith,by linarith⟩),
      two_mul]
    exact add_le_add (min_le_left _ _) (min_le_left _ _)
  exact indicator_nonneg (fun _ _ => by linarith) _

/-- B2–B4 use the reader for every real cap, and the bound for every positive cap. -/
theorem capReaders : CapReaders := by
  intro T ht A B sep L
  let w := Observe.scan T A B sep ht anchorVacancy
  refine ⟨fun z => Observe.cappedVersion w z L,?_⟩
  intro hL n hn o ho
  obtain ⟨f,hf,ef⟩ := Observe.densityVersion w o.2 L
  have hm : Measurable (density n T A B o L) := by
    have e : density n T A B o L = fun b => f (n,o.1,b) :=
      funext fun b => (ef n hn o.1 (Ioo_subset_Icc_self ho) b).symm
    rw [e]
    exact hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  let D := atAge n T A B o.1
  let a := maximum n T A
  let d := maximum n T B
  have nn : ∀ b, 0 ≤ density n T A B o L b := cappedGain_nonneg hL.le D a d o.2
  have hi : Integrable (gain D o.2) := ((balance_at anchorVacancy ht sep hn o.1).2.2.1 o.2).1
  have le : ∀ b, density n T A B o L b ≤ gain D o.2 b := cappedGain_le D a d L o.2
  have h : Integrable (density n T A B o L) := by
    refine hi.mono' hm.aestronglyMeasurable (.of_forall fun b => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (nn b)]
    exact le b
  refine ⟨h,integral_nonneg nn,le_min (integral_mono h hi le) ?_⟩
  let I := Icc (a-d-L) (a-d+L)
  have hI : Integrable (I.indicator fun _ : ℝ => 2*L) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  refine (integral_mono h hI (cappedGain_window hL.le D a d o.2)).trans_eq ?_
  rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc_of_le (by linarith),
    smul_eq_mul]
  ring

end TetrominoDeposition.Sh.Vacancy
