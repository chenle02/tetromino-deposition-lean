/-
Le Chen. T:line-variance (c), L:jar-time.
The one-step probabilities on the mesh, for an arbitrary joint mark law.
-/
module

public import TetrominoDeposition.EveryJar.FrequentTimeProofGrid
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function

namespace TetrominoDeposition.EveryJar.FrequentGrid

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

/-- Evaluate a test on the input space. -/
def chance (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) (S : Set Catalogue) :=
  P.real (recordOf N B ⁻¹' S)

lemma chance_nonneg (S : Set Catalogue) : 0 ≤ chance P N B S := measureReal_nonneg

lemma chance_union (A D : Set Catalogue) :
    chance P N B (A ∪ D) ≤ chance P N B A + chance P N B D :=
  measureReal_union_le (μ := P) (recordOf N B ⁻¹' A) (recordOf N B ⁻¹' D)

lemma chance_choices (D : ℤ × ℤ → Set Catalogue) (u : ℝ)
    (hu : ∀ j ∈ choices, chance P N B (D j) ≤ u) :
    chance P N B (⋃ j ∈ choices, D j) ≤ 24 * u := by
  unfold chance
  rw [preimage_iUnion₂]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hu).trans ?_)
  simp [choices_card]

/-- The past test factors through the stopped record almost surely.
The fresh interval has the original input law, independently of the past. -/
lemma chance_step [IsProbabilityMeasure P] (h : Inputs μ P N B) (d : Time) (k : ℕ) (y : ℤ) (f : Bool)
    (a : ℝ) {D : Set Catalogue} (hd : MeasurableSet D) :
    chance P N B (combine (tick 0 d k) (grid μ d k y f a) D) =
      chance P N B (grid μ d k y f a) * chance P N B D := by
  let s := tick 0 d k
  let A := grid μ d k y f a
  let X := recordOf N B
  have he : (atCut s ∘ X) ⁻¹' A =ᵐ[P] X ⁻¹' A := by
    filter_upwards [regular_ae h.1] with ω hω
    exact grid_cut hω (B ω) μ d k y f a le_rfl
  obtain ⟨hi, hl⟩ := cut_inputs h s
  have he' := hi.measure_inter_preimage_eq_mul A D (grid_meas _ _ _ _ _ _) hd
  rw [hl.measure_mem_eq hd] at he'
  have ha : P ((atCut s ∘ X) ⁻¹' A) = P (X ⁻¹' A) := measure_congr he
  have he'' : P (X ⁻¹' A ∩ (resumeAt s ∘ X) ⁻¹' D) = P (X ⁻¹' A) * P (X ⁻¹' D) := by
    rw [← ha, ← he']
    exact measure_congr (EventuallyEqSet.inter he.symm EventuallyEqSet.rfl)
  exact (congrArg ENNReal.toReal he'').trans ENNReal.toReal_mul

lemma chance_idle (h : Inputs μ P N B) (d : Time) (i : ℤ) :
    chance P N B (idle d i) = Real.exp (-(d : ℝ)) := by
  have he : {ω | N ω i d = 0} =ᵐ[P] {ω | N ω i d - N ω i 0 = 0} := by
    filter_upwards [h.1.2.1] with ω hω
    simp [(hω i).1]
  change P.real {ω | N ω i d = 0} = _
  rw [measureReal_congr he, (h.1.2.2.2.2 i 0 d bot_le).measureReal_eq
    (p := fun k => k = 0) (measurableSet_singleton _), tsub_zero]
  change (poissonMeasure d).real {0} = _
  rw [poissonMeasure_real_singleton]
  simp

lemma chance_hit (h : Inputs μ P N B) (d : Time) (i : ℤ) :
    chance P N B (hit d i) ≤ (d : ℝ) := by
  have he : {ω | N ω i d ≠ 0} =ᵐ[P] {ω | delta N i 0 (0 + d) ω ≠ 0} := by
    filter_upwards [h.1.2.1] with ω hω
    simp [delta, (hω i).1]
  exact (measureReal_congr he).le.trans (delta_nonzero h.1 i 0 d)

lemma rare_mass (μ : Measure Mark) [IsProbabilityMeasure μ] :
    μ.real {g | μ.real {g} < 1 / 8192} ≤ 40 / 8192 := by
  classical
  let S := Finset.univ.filter (fun g : Mark => μ.real {g} < 1 / 8192)
  have hc : S.card ≤ 40 := Finset.card_le_univ S |>.trans (by decide)
  have hsub : {g | μ.real {g} < 1 / 8192} ⊆ ⋃ g ∈ S, ({g} : Set Mark) :=
    fun g hg => mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ g,hg⟩) rfl
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (s := S) (g := fun _ => (1 : ℝ) / 8192)
    (fun g hg => (Finset.mem_filter.mp hg).2.le)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc' : (S.card : ℝ) ≤ 40 := by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_right hc' (by norm_num : (0 : ℝ) ≤ 1 / 8192)).trans_eq
    (by norm_num)

lemma chance_rare [IsProbabilityMeasure μ] (h : Inputs μ P N B) (d : Time) (i : ℤ) :
    chance P N B (rare μ d i) ≤ (d : ℝ) * (40 / 8192) := by
  let A : Set Counts := {n | n i d ≠ 0}
  let R : Set Mark := {g | μ.real {g} < 1 / 8192}
  let D : Set Marks := {b | b (i,0) ∈ R}
  have ha : MeasurableSet A :=
    ((measurable_pi_apply d).comp (measurable_pi_apply i) (measurableSet_singleton 0)).compl
  have hr : MeasurableSet R := (to_countable _).measurableSet
  have hd : MeasurableSet D := measurable_pi_apply (i,0) hr
  have hD : P.real (B ⁻¹' D) = μ.real R :=
    (h.2.2.2.2 (i,0)).measureReal_eq (p := fun g => g ∈ R) hr
  have e : chance P N B (rare μ d i) = chance P N B (hit d i) * P.real (B ⁻¹' D) :=
    (congrArg ENNReal.toReal
      (h.2.2.1.measure_inter_preimage_eq_mul A D ha hd)).trans ENNReal.toReal_mul
  rw [e, hD]
  exact mul_le_mul (chance_hit h d i) (rare_mass μ) measureReal_nonneg d.coe_nonneg

end TetrominoDeposition.EveryJar.FrequentGrid
