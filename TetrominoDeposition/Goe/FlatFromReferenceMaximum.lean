/- Flat output of the candidate at duration one. Measurability and attainment. -/
module

public import TetrominoDeposition.Goe.CandidateTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

namespace FlatTransfer
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {K : Ω → Field}

def value (k : Field) := forward (step 1 k) (fun _ => 0) 0

lemma continuous_entry (hk : CandidateField P K) (ω : Ω) :
    Continuous fun x => K ω 0 x 1 0 :=
  (hk.continuous ω).comp_continuous
    (show Continuous fun x : ℝ => (((0:ℝ),x),(1:ℝ),(0:ℝ)) from by fun_prop) (by intro x; exact (zero_lt_one : (0:ℝ) < 1))

lemma measurable_value (hk : CandidateField P K) :
    Measurable fun ω => value (K ω) := by
  let d := range fun q : ℚ => (q : ℝ)
  have hd : Dense d := Rat.denseRange_cast
  let : Countable d := (countable_range _).to_subtype
  have e (ω : Ω) : (⨆ x : d, K ω 0 x 1 0) = value (K ω) := by
    simpa only [value, forward, step, zero_add] using hd.ciSup' (continuous_entry hk ω)
  simp_rw [← e]
  have := hk.measurable
  exact Measurable.iSup fun _ => by fun_prop

/-- A single strip suffices because only the output at zero is observed. -/
lemma maximum (hk : CandidateField P K) :
    ∀ᵐ ω ∂P, IsGreatest (range fun x => K ω 0 x 1 0) (value (K ω)) := by
  obtain ⟨c,C,k,hc,_,strip⟩ := hk.strip
  let bounded := fun (u : ℝ) (ω : Ω) =>
    ∀ x, -(C*x^2) - C*u^k ≤ K ω 0 x 1 0 ∧ K ω 0 x 1 0 ≤ -(c*x^2) + C*u^k
  have ae : ∀ᵐ ω ∂P, ∃ u, bounded u ω := by
    rw [ae_iff]
    have he : Tendsto (fun u : ℝ => ENNReal.ofReal (C * Real.exp (-u))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto he ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    refine le_trans (measure_mono ?_) (strip 1 0 u one_pos hu)
    intro ω hω h
    apply hω
    refine ⟨u, fun x => ?_⟩
    simpa [stepsOf, step] using h 0 (by simp) x
  filter_upwards [ae] with ω hω
  obtain ⟨u,hu⟩ := hω
  let R := max 1 (2*(C*u^k)/c)
  have hz : (0:ℝ) ∈ Icc (-R) R := abs_le.mp (by simp [R])
  obtain ⟨x,hx,best⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ (continuous_entry hk ω).continuousOn
  have hs : IsGreatest (range fun y => K ω 0 y 1 0) (K ω 0 x 1 0) := by
    refine ⟨⟨x,rfl⟩, ?_⟩
    rintro _ ⟨y,rfl⟩
    by_cases hy : |y| ≤ R
    · exact best (abs_le.mp hy)
    refine le_trans ?_ (best hz)
    have h1 : 1 ≤ |y| := (le_max_left _ _).trans (le_of_not_ge hy)
    have h2 : 2*(C*u^k) ≤ y^2*c := by
      apply (div_le_iff₀ hc).mp
      refine ((le_max_right _ _).trans (le_of_not_ge hy)).trans ?_
      simpa only [← sq, sq_abs] using le_mul_of_one_le_left (abs_nonneg y) h1
    have low := (hu 0).1
    simp at low
    linarith [(hu y).2]
  simp only [value, forward, step, zero_add, iSup, hs.csSup_eq]
  exact hs

end FlatTransfer
end TetrominoDeposition.Goe
