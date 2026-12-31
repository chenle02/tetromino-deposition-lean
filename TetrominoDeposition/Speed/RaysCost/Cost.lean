/-
Le Chen. The affine cost bound from the two signed interpolations. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysCost.CostPoint
public import TetrominoDeposition.Speed.RaysCost.CostProduct
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Speed.RaysCost

open Graphical Cell Ages Rays

/-- Average both endpoint errors and both signed mixtures over the independent
initial profiles, keeping the same clock realization in all four terms. -/
lemma cost {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {l r u ν h : ℝ}
    {μ₁ μ₂ : Measure (Profile ℝ)} (hp : Piece X l r u ν h)
    (hD : ∀ᶠ T : ℝ in atTop, 0 < D X u T) (hl : Law X l μ₁) (hr : Law X r μ₂)
    (el : EndEstimate X l u ν μ₁) (er : EndEstimate X r u ν μ₂)
    (small : Small X l r u ν h μ₁ μ₂) : Cost X u ν h := by
  intro A hA
  have : IsProbabilityMeasure μ₁ := hl.1.1
  have : IsProbabilityMeasure μ₂ := hr.1.1
  obtain ⟨L,htl,hil⟩ := el.2.1 A hA
  obtain ⟨R,htr,hir⟩ := er.2.1 A hA
  let ρ := μ₁.prod μ₂
  have p₁ : MeasurePreserving (fun z : (Profile ℝ × Profile ℝ) × Ω => (z.1.1,z.2))
      (ρ.prod X.law) (μ₁.prod X.law) :=
    (measurePreserving_fst (μ := μ₁) (ν := μ₂)).prod (MeasurePreserving.id X.law)
  have p₂ : MeasurePreserving (fun z : (Profile ℝ × Profile ℝ) × Ω => (z.1.2,z.2))
      (ρ.prod X.law) (μ₂.prod X.law) :=
    (measurePreserving_snd (μ := μ₁) (ν := μ₂)).prod (MeasurePreserving.id X.law)
  have vl : Vanishes (μ₁.prod X.law) (fun T z => |L T z|) :=
    ⟨hil.mono fun _ i => i.1.abs,htl⟩
  have vr : Vanishes (μ₂.prod X.law) (fun T z => |R T z|) :=
    ⟨hir.mono fun _ i => i.1.abs,htr⟩
  have vm (θ : ℝ) (he : |θ| = h/4) :
      Vanishes (ρ.prod X.law) (fun T z => |mix X l r u ν θ T z|) := by
    obtain ⟨hi,ht⟩ := small θ he
    exact ⟨hi.mono fun _ i => i.abs,ht⟩
  have hh : |h/4| = h/4 := abs_of_nonneg (by linarith only [hp.pos])
  have vs := (vm (h/4) hh).add (vm (-(h/4)) ((abs_neg _).trans hh))
  have hg := (vs.add (vl.comp p₁)).add (vr.comp p₂)
  refine average_cost (X := X) (A := A) (u := u) (ν := ν) (h := h) hg ?_ ?_
  · intro T z
    exact add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (abs_nonneg _)) (abs_nonneg _)
  · filter_upwards [hD,hil,hir] with T hd h₁ h₂
    filter_upwards [p₁.quasiMeasurePreserving.ae h₁.2,
      p₂.quasiMeasurePreserving.ae h₂.2] with z hz₁ hz₂ x y hb q hs
    exact cost_point (z := z) (L := L T (z.1.1,z.2)) (R := R T (z.1.2,z.2))
      hp hd hs (hz₁ x y hb) (hz₂ x y hb)

end TetrominoDeposition.Speed.RaysCost
