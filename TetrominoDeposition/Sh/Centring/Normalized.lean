/-
Le Chen. P:sh-chord. Put the estimates together on the entire normalized time interval.
Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Physical
public import TetrominoDeposition.Sh.Centring.Short

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring.Saving

open Graphical Cell Cell.Chord

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {a c o κ : ℝ}

/-- On a fixed model, take a common constant for physical times above
and below one. The split occurs at normalized time λ. -/
lemma normalized (hmean : MarkMeanTail.{w}) (hbias : MarkBiasBound.{w})
    (hμ : 0 < chordClock μ) (h : Inputs μ P N B)
    {z ω : ℝ} (hg : ChordSecants (chordSpeed μ P N B) z ω) :
    ∃ γ U C : ℝ, 0 < γ ∧ γ < 1/2 ∧ 0 < U ∧ 0 < C ∧
      ∀ s : ℝ, 1 ≤ s → ∀ u : ℝ, |u| ≤ U → ∀ y : ℤ,
        let X := fun ξ => chordScore μ N B s u y ξ - s * chordSpeed μ P N B u
        Integrable (fun ξ => (X ξ)^4) P ∧ (∫ ξ, (X ξ)^4 ∂P) ≤ (C*s^(1/2-γ))^4 := by
  obtain ⟨γ,U,C,hγ,hγ',hU,hC,large⟩ := physical hmean hbias hμ h hg
  obtain ⟨L,hL,small⟩ := short hμ h hU
  let β : ℝ := 1/2-γ
  let M := max L (C*(1/chordClock μ)^β)
  have hM : 0 < M := hL.trans_le (le_max_left _ _)
  refine ⟨γ,U,M,hγ,hγ',hU,hM,?_⟩
  intro s hs u hu y X
  have hs' := zero_le_one.trans hs
  rcases le_total s (chordClock μ) with hst|hst
  · obtain ⟨hi,hb⟩ := small s hs hst u hu y
    have h₁ : L ≤ M*s^β := (le_max_left _ _).trans
      (le_mul_of_one_le_right hM.le (Real.one_le_rpow hs (sub_nonneg.mpr hγ'.le)))
    exact ⟨hi,hb.trans (pow_le_pow_left₀ hL.le h₁ 4)⟩
  let t := chordTime μ s
  have ht : (t:ℝ) = s/chordClock μ := Real.coe_toNNReal _ (div_nonneg hs' hμ.le)
  have ht' : 1 ≤ (t:ℝ) := by rw [ht]; exact (one_le_div hμ).mpr hst
  have hv : s*chordSpeed μ P N B u = (t:ℝ)*velocity P N B u := by
    rw [ht,chordSpeed]
    ring
  obtain ⟨hi,hb⟩ := large t ht' u hu y
  have hmul : C*(t:ℝ)^β ≤ M*s^β := by
    rw [ht,← one_div_mul_eq_div,Real.mul_rpow (by positivity) hs',← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs' _)
  have he : X = fun ξ => scoreFromZero N B .output u y t ξ - (t:ℝ)*velocity P N B u := by
    unfold X
    rw [hv]
    rfl
  rw [he]
  exact ⟨hi,hb.trans (pow_le_pow_left₀ (by positivity) hmul 4)⟩

end TetrominoDeposition.Sh.Link.Centring.Saving
