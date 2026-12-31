/-
Le Chen. Choose the local tests before the packing bound. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.SourceProof
public import TetrominoDeposition.Shells.Count.ScaleProof
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

open Variables (Scales)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {μ : Measure AxisZ} [IsProbabilityMeasure μ]
  {S : Scales} {v : ℝ → ℝ} {r W C K ξ : ℝ}

lemma intersect_tests {G G' : Centre → Set AxisZ}
    (hg : Tests μ r W (ξ/2) G) (hg' : Tests μ r W (ξ/2) G') :
    Tests μ r W ξ (fun z => G z ∩ G' z) := by
  intro z
  obtain ⟨h₁,h₂,h₃⟩ := hg z
  obtain ⟨h₄,h₅,h₆⟩ := hg' z
  refine ⟨h₁.inter h₄,?_,?_⟩
  · intro X Y hx hy he
    exact congrArg₂ And (h₂ X Y hx hy he) (h₅ X Y hx hy he)
  · have h := measureReal_union_add_inter (μ := μ) (s := G z) h₄
    have hu : μ.real (G z ∪ G' z) ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    linarith only [h,hu,h₃,h₆]

lemma uniform_zero (P : Measure Ω) (f : Ω → AxisZ) (μ : Measure AxisZ)
    [IsProbabilityMeasure μ] (hc : ∀ X, RegularAxis X → Cutting X)
    (v r B W C : ℝ) (D : ℕ) :
    Uniform P f μ v r B W C 0 D 1 (fun _ => univ) := by
  intro Y _ ν _ N a ha
  obtain ⟨E,he⟩ := reads_evidence ha hc v N r B W C
  exact ⟨E,he,fun _ _ z _ _ _ => moment_zero _ _ _ _ _ z⟩

end TetrominoDeposition.Shells.Count
