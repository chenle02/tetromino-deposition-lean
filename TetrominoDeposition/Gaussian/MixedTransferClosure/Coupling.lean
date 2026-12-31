/-
Le Chen. Common recent clocks and the two marginals of a test. G03, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.MixedTransferClosure.Cutoff
public import TetrominoDeposition.Gaussian.MixedTransferClosure.Flat

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Gaussian.Transfer

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {σ : Law} {X : Ages.Diagram Ω}

/-- One stationary sample for all the bonds in the test. The flat sample
uses the first coordinate of exactly the same product space. -/
def Coupled (σ : Law) (X : Ages.Diagram Ω) (r : Time) (A : ℝ) : Prop :=
  ∃ Y : Ω × Profile ℝ → Profile ℝ, HasLaw Y σ (X.law.prod σ) ∧
    ∀ i : ℤ,
      Integrable (fun p => jump (Y p) (flat X r p.1) i) (X.law.prod σ) ∧
      (∫ p, jump (Y p) (flat X r p.1) i ∂X.law.prod σ) ≤ A

lemma recent_coupling {B : ℝ → ℝ} {ν : Law}
    (hr : RecentClocks.{u} X.α B) (hl : X.FlatLimit ν)
    (hi : X.Invariant ν) (he : physicalLaw X ν = σ) :
    IsProbabilityMeasure σ ∧ ∃ A r₀ : ℝ, 0 < A ∧ 1 ≤ r₀ ∧
      ∀ r : Time, r₀ ≤ (r : ℝ) → Coupled σ X r (A / B r) := by
  subst σ
  obtain ⟨A, r₀, hA, h₀, h⟩ := hr
  obtain ⟨hp, hc⟩ := (h Ω X rfl).2 ν hl hi
  refine ⟨hp, A, r₀, hA, h₀, ?_⟩
  intro r ht
  obtain ⟨hy, hb⟩ := hc r ht
  refine ⟨_, hy, fun i => ?_⟩
  obtain ⟨hg, hf, bound⟩ := hb i
  simp only [flat_bond] at hf bound
  exact ⟨(hg.sub hf).abs, bound⟩

lemma Coupled.expectations [IsProbabilityMeasure σ] {m : ℕ} {K L A q : ℝ} {r : Time}
    (h : Coupled σ X r A) (hs : Fourth σ id m K)
    (hf : Fourth X.law (flat X r) m L) (hq : 0 < q) (a : Test m) :
    |(∫ Y, a.prod Y ∂σ) - (∫ ω, a.prod (flat X r ω) ∂X.law)| ≤
      q * (m * (A + A)) + 4 / q^2 * (K * (m : ℝ)^2 + L * (m : ℝ)^2) := by
  obtain ⟨Y, hy, hj⟩ := h
  have hfst : HasLaw Prod.fst X.law (X.law.prod σ) := measurePreserving_fst.hasLaw
  rw [← hy.integral_comp (f := a.prod) (a.integrable hs).aestronglyMeasurable,
    ← hfst.integral_comp (a.integrable hf).aestronglyMeasurable]
  exact a.compare (hs.pull hy) (hf.pull hfst) hj hq

end TetrominoDeposition.Gaussian.Transfer
