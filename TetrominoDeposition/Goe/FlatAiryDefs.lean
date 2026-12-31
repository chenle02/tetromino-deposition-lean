/-
Le Chen. The Fredholm series of the extended Airy kernel, definitions only.
The declarations are copied unchanged, with their names, from the package airy1-gumbel-lean by
Le Chen (Apache-2.0) at commit 3ede111e, files Airy/Airy.lean, Airy/AiryReal.lean,
AiryKernel/BackwardAiry.lean, FddMeasure/FredholmSeries.lean and FddMeasure/AiryExtendedPath.lean.
See Airy1GumbelContrib/LICENSE and Airy1GumbelContrib/NOTICE.md.
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace Complex

open Nat FormalMultilinearSeries

local notation "F̃₀₁(" b ")" => regularizedHGFun 0 {(b : ℂ)}

/-- The Airy function of the first kind, `Ai(z)`.

Defined by the hypergeometric representation DLMF 9.4.1 with `ζ = z³/9`: using the
regularized `₀F̃₁(; b; w) = ₀F₁(; b; w) / Γ(b)`,
`Ai(z) = 3^(−2/3) · ₀F̃₁(; 2/3; z³/9) − 3^(−4/3) · z · ₀F̃₁(; 4/3; z³/9)`.
(The power of the second prefactor uses `Γ(4/3) = Γ(1/3)/3`.) -/
@[pp_nodot]
noncomputable def airyAi (z : ℂ) : ℂ :=
  (3 : ℂ) ^ (-2 / 3 : ℂ) * F̃₀₁(2 / 3) (z ^ 3 / 9) -
    (3 : ℂ) ^ (-4 / 3 : ℂ) * z * F̃₀₁(4 / 3) (z ^ 3 / 9)

end Complex

/-- The real-valued Airy function of the first kind on `ℝ`.  It equals `Complex.airyAi` at
real points (`airyAiReal_ofReal`). -/
noncomputable def airyAiReal (x : ℝ) : ℝ := (Complex.airyAi (x : ℂ)).re

/-- The heat kernel at temperature `T`: `(4πT)^{-1/2} exp(-v²/(4T))`.  Theorems are
stated for `0 < T`. -/
noncomputable def heatKernel (T v : ℝ) : ℝ :=
  (4 * Real.pi * T)^(-1/2 : ℝ) * Real.exp (-v^2 / (4 * T))

namespace AiryFdd

/-- The degree-`k` Fredholm coefficient of a real kernel on a measured space. -/
noncomputable def kernelFredholmCoeff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (k : ℕ) : ℝ :=
  (1 / (k.factorial : ℝ)) *
    ∫ x : Fin k → X, Matrix.det (fun i j => K (x i) (x j)) ∂(Measure.pi (fun _ => μ))

/-- The Fredholm series with the sign convention for the determinant of the identity minus
the kernel operator. -/
noncomputable def kernelFredholmSeries {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * kernelFredholmCoeff μ K k

/-- Counting measure on observation times times Lebesgue measure on the spatial coordinate. -/
noncomputable def airySiteMeasure (I : Finset ℝ) : Measure (I × ℝ) :=
  (Measure.count : Measure I).prod volume

/-- The extended Airy₁ kernel, with the heat term on strictly increasing time pairs. -/
noncomputable def airyExtendedKer (u v s₁ s₂ : ℝ) : ℝ :=
  Real.exp ((v - u) * (s₁ + s₂) + (2 / 3) * (v - u) ^ 3) *
    airyAiReal (s₁ + s₂ + (v - u) ^ 2) -
  (if u < v then heatKernel (v - u) (s₁ - s₂) else 0)

/-- The zero-based rank of an observation time in increasing order. -/
noncomputable def airyTimeRank (I : Finset ℝ) (i : I) : ℕ :=
  (I.filter (fun u => u < (i : ℝ))).card

/-- The polynomial weight at a tagged site, increasing in the time rank. -/
noncomputable def airyRankGauge (I : Finset ℝ) (i : I) (s : ℝ) : ℝ :=
  (1 + s ^ 2) ^ (2 * airyTimeRank I i)

/-- The extended Airy₁ kernel restricted to the open upper half-lines, with the row weight
divided by the column weight. -/
noncomputable def airyRankCutKer (I : Finset ℝ) (x : I → ℝ) :
    (I × ℝ) → (I × ℝ) → ℝ :=
  fun p q =>
    if x p.1 < p.2 ∧ x q.1 < q.2 then
      airyRankGauge I p.1 p.2 / airyRankGauge I q.1 q.2 *
        airyExtendedKer (p.1 : ℝ) (q.1 : ℝ) p.2 q.2
    else 0

end AiryFdd
