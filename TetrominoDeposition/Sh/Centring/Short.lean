/-
Le Chen. P:sh-chord. Fourth moment on bounded normalized durations, including short
physical times. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Mean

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

/-- The physical argument begins at time one. Use comparison on a
single bounded interval for normalized durations below the clock rate. -/
lemma short (hμ : 0 < chordClock μ) (h : Inputs μ P N B) {U : ℝ} (hU : 0 < U) :
    ∃ L : ℝ, 0 < L ∧ ∀ s : ℝ, 1 ≤ s → s ≤ chordClock μ →
      ∀ u : ℝ, |u| ≤ U → ∀ y : ℤ,
        let X := fun ξ => chordScore μ N B s u y ξ - s * chordSpeed μ P N B u
        Integrable (fun ξ => (X ξ)^4) P ∧ (∫ ξ, (X ξ)^4 ∂P) ≤ L^4 := by
  obtain ⟨C,c,hC,hc,test⟩ := Speed.comparison.{w} μ hμ U hU.le
  let T := max 1 (chordClock μ)
  let D := max 4 (max (2*(C+8)/c) (2*C*logFactor 1))
  have hT : 1 ≤ T := le_max_left _ _
  have hd₁ : 4 ≤ D := le_max_left _ _
  have hd₂ : 2*(C+8) ≤ c*D := by
    rw [mul_comm c]
    exact (div_le_iff₀ hc).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hd₃ : 2*C*logFactor 1 ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  let L := D*longScale 1 T
  have hR := long_one one_pos hT
  have hL : 0 < L := mul_pos (by linarith only [hd₁]) (zero_lt_one.trans_le hR)
  refine ⟨2*L,by positivity,?_⟩
  intro s hs hs' u hu y X
  have hs₀ := zero_le_one.trans hs
  have hst : s ≤ T := hs'.trans (le_max_right _ _)
  obtain ⟨hi,hlo,hhi,htail⟩ := test Ω P N B h s hs₀ u hu y
  have hbound := hhi.trans (mul_le_mul_of_nonneg_left
    (Envelope.bias_below one_pos hs₀ hst hT) hC.le)
  have hh : ∀ x : ℝ, L ≤ x → P.real {ξ | x < |X ξ|} ≤ (L/x)^8 := by
    intro x hx
    have ht := Envelope.comparisonPower hC hc (show (0:ℝ) < 8 by norm_num)
      hs₀ hst hT hR (long_time one_pos hT) hd₁ hd₂ hlo
      (by linarith only [hbound,mul_le_mul_of_nonneg_right hd₃ (zero_le_one.trans hR)])
      htail (hL.trans_le hx)
    norm_num at ht
    exact ht
  obtain ⟨hi',hb⟩ := MeanTail.fourth (b:=s*chordSpeed μ P N B u) hi hL hh
  exact ⟨hi',hb.trans (by linarith only [show 0 ≤ L^4 by positivity])⟩

end TetrominoDeposition.Sh.Link.Centring.Saving
