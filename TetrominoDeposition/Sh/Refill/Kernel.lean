/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.MeshRoom

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

namespace Watch
open AnchorTestCount

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ} {d : Data}
  {ρ ζ τ K q σ γ t b₀ : ℝ} {i j k : ℕ} {z y : Cut}

structure Kernel (P : Measure Ω) (N : Ω → Counts) where
  weight : Box → Set Counts → Ω → ℝ≥0∞
  meas : ∀ A E, MeasurableSet E → Measurable (weight A E)
  out : ∀ A E, MeasurableSet E → Off N (region A) (weight A E)
  integrate : ∀ A E, MeasurableSet E → ∀ f, Measurable f → Off N (region A) f →
    (∫⁻ ω, f ω * weight A E ω ∂P) = 2 * ∫⁻ ω, f ω * hit N E ω ∂P
  lower : ∀ A E, MeasurableSet E → ∀ᵐ ω ∂P, ∀ H : Set Ω, MeasurableSet H →
    4/5 ≤ P.real H → (∀ y ∈ H, ∃ n ∈ E, A.Filled (N ω) (N y) n) → 1 ≤ weight A E ω

lemma kernel (h : Redraw P N) : Nonempty (Kernel P N) := by
  choose! a hm ho hi hl using h
  refine ⟨⟨fun A E ω => 2*a A E ω,fun A E hE => measurable_const.mul (hm A E hE),
    ?_,?_,?_⟩⟩
  · intro A E hE
    obtain ⟨F,hF,he,hg⟩ := ho A E hE
    refine ⟨fun n => 2*F n,measurable_const.mul hF,by rw [he];rfl,fun m n h₁ h₂ h₃ => ?_⟩
    exact congrArg (fun x => 2*x) (hg m n h₁ h₂ h₃)
  · intro A E hE f hf hout
    rw [← hi A E hE f hf hout]
    simp_rw [mul_left_comm (f _) (2 : ℝ≥0∞)]
    exact lintegral_const_mul _ (hf.mul (hm A E hE))
  · intro A E hE
    filter_upwards [hl A E hE] with ω hω
    intro H hH hp ha
    have hl' : 1 ≤ 2 * P H := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P H),← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by rw [measureReal_def] at hp;linarith)
    exact hl'.trans (mul_le_mul_right (hω H hH ha) _)

omit [IsProbabilityMeasure P] in
lemma Kernel.mean (a : Kernel P N) (A : Box) {E : Set Counts} (hE : MeasurableSet E) :
    (∫⁻ ω, a.weight A E ω ∂P) = 2 * ∫⁻ ω, hit N E ω ∂P := by
  have h := a.integrate A E hE (fun _ => 1) measurable_const
    ⟨fun _ => 1,measurable_const,rfl,fun _ _ _ _ _ => rfl⟩
  simpa only [one_mul] using h

end Watch

end TetrominoDeposition.Sh.Refill
