/-
Le Chen. Conditioning on arbitrary independent lists of offers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Data
import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

variable {Z : Type} [MeasurableSpace Z] {c : ℝ} {E : Z → AxisZ → Prop}

/-- A representative for all offers on the same support. -/
def Joint (E : Z → AxisZ → Prop) : Prop :=
  ∃ A : Set (Z × AxisZ), MeasurableSet A ∧
    ∀ X, RegularAxis X → FiniteSearch X → ∀ z, (z,X) ∈ A ↔ E z X

lemma joint_product {A : Set (Z × AxisZ)} (hA : MeasurableSet A)
    {μ : Measure AxisZ} [IsProbabilityMeasure μ] (hc : 0 ≤ c)
    (h : ∀ z, μ.real {X | (z,X) ∈ A} ≤ c) (ν : Measure Z) [IsProbabilityMeasure ν] :
    (ν.prod μ).real A ≤ c := by
  have hl : ν.prod μ A ≤ ∫⁻ _ : Z, ENNReal.ofReal c ∂ν := by
    rw [Measure.prod_apply hA]
    refine lintegral_mono fun z => ?_
    change μ {X | (z,X) ∈ A} ≤ ENNReal.ofReal c
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mpr (h z)
  rw [lintegral_const,measure_univ,mul_one] at hl
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq (ENNReal.toReal_ofReal hc)

universe u

namespace Data

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)

lemma uniform (he : Joint E) (hc : 0 ≤ c)
    (h : ∀ z, D.law.real {ω | E z (D.read ω)} ≤ c) : Uniform D.μ c E := by
  obtain ⟨A,hA,ha⟩ := he
  have hu (z : Z) : D.μ.real {X | (z,X) ∈ A} ≤ c := by
    have hm : MeasurableSet {X | (z,X) ∈ A} := hA.preimage measurable_prodMk_left
    rw [D.transport hm]
    refine le_trans ?_ (h z)
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [D.support] with ω hω
    exact (ha (D.read ω) hω.1 hω.2 z).mp
  exact ⟨A,hA,ha,hu,fun ν _ => joint_product hA hc hu ν⟩

end Data

end TetrominoDeposition.Shells.Diameter
