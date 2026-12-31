/-
Le Chen. The two width convergence rates from zero. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.CountRelaxation
public import TetrominoDeposition.Ring.FreshClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {π : Measure (Surface L)} {g : Mark}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Stream L} {N : Ω → ℕ}

lemma independent_mean {Q : Measure ℕ} (h : IID P (letterLaw L μ) Z) (hi : IndepFun N Z P)
    (hn : HasLaw N Q P) {F : ℕ × Stream L → ℝ} (mf : Measurable F)
    (hf : Integrable (fun ω => F (N ω,Z ω)) P) :
    Integrable (fun n => ∫ z, F (n,z) ∂streamLaw L μ) Q ∧
    (∫ ω, F (N ω,Z ω) ∂P) = ∫ n, ∫ z, F (n,z) ∂streamLaw L μ ∂Q := by
  have hl := hi.hasLaw_prod hn h.stream
  have hF : Integrable F (Q.prod (streamLaw L μ)) := by
    rw [← hl.map_eq]
    exact (integrable_map_measure mf.aestronglyMeasurable hl.aemeasurable).mpr hf
  exact ⟨hF.integral_prod_left,(hl.integral_comp hF.aestronglyMeasurable).trans
    (integral_prod F hF)⟩

lemma width_time (ha : Admissible L μ) (hs : Stationary μ π)
    (hg : Cell.interacting g) (hm : 0 < μ.real {g}) (h : IID P (letterLaw L μ) Z)
    (mn : Measurable N) (hi : IndepFun N Z P) (t : Time)
    (ht : HasLaw N (poissonMeasure (L*t)) P) :
    |(∫ ω, widthSq (height (Z ω) (N ω)) ∂P) - saturated π| ≤
      4 * rangeBound L μ * Real.exp (-resetChance L μ g * t / 4) := by
  let A := fun n => ∫ z, widthSq (height z n) ∂streamLaw L μ
  let Q := poissonMeasure (L*t)
  let B := rangeBound L μ
  have hB : 0 ≤ B := by unfold B rangeBound; positivity
  have hw := (((ringSpread L μ ha (mass_of_atom hg hm)).2 _ _ Z h).2 N mn hi t ht).1
  obtain ⟨ia,he⟩ := independent_mean h hi ht (F := fun p => widthSq (height p.2 p.1))
    (measurable_widthSq.comp (height_meas L)) hw
  have ha' : Integrable A Q := ia
  obtain ⟨hp,hu⟩ := chance_bounds ha hm
  have hv : resetChance L μ g ≤ 1/2 := hu.trans (by norm_num)
  have ib := bounded_sequence (P := Q)
    (blockError_bounds L hp.le (show resetChance L μ g ≤ 1 by linarith))
  have eq : (∫ n, A n - saturated π ∂Q) = (∫ n, A n ∂Q) - saturated π := by
    rw [integral_sub ha' (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [he,← eq]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (ha'.sub (integrable_const _)).abs (ib.const_mul (2*B))
    (width_count ha hs hg hm)).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (blockError_mean L hp hv t) (by positivity : 0 ≤ 2*B)).trans_eq
    (by dsimp [B]; ring)

theorem widthConvergence.{u} : WidthConvergence.{u} := by
  intro L _ μ _ ha π hs g hg hm ρ S _ P _ Z h
  refine ⟨fun n => ?_,fun _ mn hi t ht => width_time ha hs hg hm h mn hi t ht⟩
  have mh : Measurable (fun z : Stream L => widthSq (height z n)) :=
    measurable_widthSq.comp ((height_meas L).comp (measurable_const.prodMk measurable_id))
  have eq := h.stream.integral_comp mh.aestronglyMeasurable
  simpa only [comp_def,eq,ρ,blockError] using
    (show |(∫ ω, widthSq (height (Z ω) n) ∂P) - saturated π| ≤
      2 * rangeBound L μ * blockError L ρ n from by
      change |(∫ ω, ((fun z => widthSq (height z n)) ∘ Z) ω ∂P) - saturated π| ≤ _
      rw [eq]
      exact width_count ha hs hg hm n)

end TetrominoDeposition.Ring
