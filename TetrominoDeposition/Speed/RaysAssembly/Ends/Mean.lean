/-
Le Chen. A2 (AffineEnds), part 2: the endpoint variable has mean zero. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Ends.Upper

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

namespace Rays.Ends

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- Y·D is the centred current at 0 plus the initial difference P 0 − P ⌊Tν⌋. -/
lemma Y_eq (e u ν T : ℝ) (z : Profile ℝ × Ω) :
    Y X e u ν T z = (currentAt X e T 0 z + z.1 0 - z.1 ⌊T * ν⌋) / D X u T := by
  simp only [Y, currentAt]
  ring_nf

variable {X}

lemma integrable_coord {μ : Measure (Profile ℝ)} [IsProbabilityMeasure μ] (hI : SlopeInvariant X e μ) (i : ℤ) :
    Integrable (fun z : Profile ℝ × Ω => z.1 i) (μ.prod X.law) :=
  (hI.1 i).1.comp_fst X.law

lemma integral_coord {μ : Measure (Profile ℝ)} [IsProbabilityMeasure μ] (hI : SlopeInvariant X e μ) (i : ℤ) :
    ∫ z : Profile ℝ × Ω, z.1 i ∂(μ.prod X.law) = 0 := by
  rw [integral_fun_fst (fun P : Profile ℝ => P i), (hI.1 i).2.1, smul_zero]

/-- Clause 1 of `EndEstimate`, at every T ≥ 0. -/
lemma mean_zero {μ : Measure (Profile ℝ)} [IsProbabilityMeasure μ] (hI : SlopeInvariant X e μ) (u ν : ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    Integrable (Y X e u ν T) (μ.prod X.law) ∧ ∫ z, Y X e u ν T z ∂(μ.prod X.law) = 0 := by
  obtain ⟨hc, hc0⟩ := (hI.2 T hT).2 0
  have hsum : Integrable (fun z : Profile ℝ × Ω =>
      currentAt X e T 0 z + z.1 0 - z.1 ⌊T * ν⌋) (μ.prod X.law) :=
    (hc.add (integrable_coord hI 0)).sub (integrable_coord hI _)
  have hY : Y X e u ν T = fun z => (currentAt X e T 0 z + z.1 0 - z.1 ⌊T * ν⌋) / D X u T :=
    funext (Y_eq X e u ν T)
  rw [hY]
  refine ⟨hsum.div_const _, ?_⟩
  rw [integral_div,
    integral_sub (f := fun z => currentAt X e T 0 z + z.1 0) (g := fun z => z.1 ⌊T * ν⌋)
      (hc.add (integrable_coord hI 0)) (integrable_coord hI _),
    integral_add (f := currentAt X e T 0) (g := fun z => z.1 0) hc (integrable_coord hI 0),
    hc0, integral_coord hI, integral_coord hI]
  simp

end Rays.Ends

end TetrominoDeposition.Speed
