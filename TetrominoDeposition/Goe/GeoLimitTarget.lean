/-
Le Chen. T:goe-flat by the short route, statements only: the subsequential limits of the
geometric model as kernels of single steps, and each clause of `StepEvolution` for such a
limit. The parts together give `Geo.GeoEvolution`.
-/
module

public import TetrominoDeposition.Goe.GeoModelTarget
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology

namespace TetrominoDeposition.Goe
namespace Geo

/-- The number of levels in a duration h at the scale m. It is h · 3 · 2^m for dyadic h and
large m. -/
def levels (h : ℝ) (m : ℕ) : ℕ := ⌊h * scale m⌋₊

/-- On the square of radius R, at the scale m, the function I is within ε of the scaled passage
of duration h from level zero, at all lattice sites. -/
def SliceNear (h R ε : ℝ) (m : ℕ) (w : Weights) (I : C(Icc (-R) R × Icc (-R) R, ℝ)) : Prop :=
  ∀ (i j : ℤ) (hi : site (scale m) 0 i ∈ Icc (-R) R)
    (hj : site (scale m) (levels h m) j ∈ Icc (-R) R),
    |scaled (scale m) w (levels h m) i j - I (⟨_, hi⟩, ⟨_, hj⟩)| ≤ ε

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]

/-- **A limit of the model** along the scales φ m. For each dyadic duration in (0,1] and each square
the scaled passages converge in law, uniformly on the square, to the step k h. The other durations
are filled in from time one by Brownian scaling. No joint law of two durations is stated. -/
structure GeoLimit (μ : Measure T) [IsProbabilityMeasure μ] (w : T → Weights) (φ : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ → Ω → ℝ → ℝ → ℝ) : Prop where
  mono : StrictMono φ
  measurable : ∀ h : ℝ, 0 < h → Measurable (k h)
  continuous : ∀ h : ℝ, 0 < h → ∀ ω, Continuous (uncurry (k h ω))
  slices : ∀ h : ℝ, IsDyadic h → 0 < h → h ≤ 1 → ∀ R : ℝ, 1 ≤ R →
    ∃ (I : ℕ → T → C(Icc (-R) R × Icc (-R) R, ℝ)) (J : Ω → C(Icc (-R) R × Icc (-R) R, ℝ)),
      (∀ ω x y, J ω (x, y) = k h ω x y) ∧ TendstoInDistribution I atTop J (fun _ => μ) P ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun m => μ {τ | ¬ SliceNear h R ε (φ m) (w τ) (I m τ)}) atTop (𝓝 0)
  filled : ∀ h : ℝ, 0 < h → ¬ (IsDyadic h ∧ h ≤ 1) → ∀ ω x y,
    k h ω x y = h ^ (1 / 3 : ℝ) * k 1 ω (x / h ^ (2 / 3 : ℝ)) (y / h ^ (2 / 3 : ℝ))

/-- The property A holds for every limit of the model. -/
def OnLimits (A : ∀ (Ω : Type) [MeasurableSpace Ω] (_ : Measure Ω) (_ : ℝ → Ω → ℝ → ℝ → ℝ), Prop) :
    Prop :=
  ∀ (T Ω : Type) [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [IsProbabilityMeasure μ]
    (w : T → Weights) (φ : ℕ → ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ → Ω → ℝ → ℝ → ℝ), FairWeights μ w → GeoLimit μ w φ P k → A Ω P k

/-! ### T6: existence, translation, composition, strips -/

/-- Every model with fair weights has a limit. -/
def LimitExists : Prop :=
  ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (w : T → Weights),
    FairWeights μ w → ∃ (φ : ℕ → ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (k : ℝ → Ω → ℝ → ℝ → ℝ), GeoLimit μ w φ P k

def LimitTranslation : Prop := OnLimits fun _ _ P k =>
  ∀ h b : ℝ, 0 < h → IdentDistrib (fun ω x y => k h ω (x + b) (y + b)) (k h) P P

def LimitStrip : Prop := OnLimits fun _ _ P k =>
  QuadraticStrip P k ∧ QuadraticStrip P (transposed k)

def LimitComposition : Prop := OnLimits fun Ω _ P k =>
  ∀ a b : ℝ, IsDyadic a → IsDyadic b → 0 < a → 0 < b → a + b ≤ 1 →
    IdentDistrib (fun (p : Ω × Ω) x y => ⨆ z : ℝ, k a p.1 x z + k b p.2 z y) (k (a + b))
      (P.prod P) P

/-! ### T7: agreement on rectangles, for output and for input intervals -/

def LimitAgreement : Prop := OnLimits fun _ _ P k => RectangleAgreement P k

def LimitAgreementReverse : Prop := OnLimits fun _ _ P k => RectangleAgreement P (transposed k)

/-! ### T8: the Brownian inputs -/

def LimitDrift : Prop := OnLimits fun Ω _ P k =>
  ∀ h : ℝ, 0 < h → ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (B : S → ℝ → ℝ), LineBrownian Q 2 B →
    IdentDistrib (fun (p : Ω × S) y => forward (k h p.1) (B p.2) y - forward (k h p.1) (B p.2) 0)
      B (P.prod Q) Q

def LimitMean : Prop := OnLimits fun Ω _ P k =>
  ∀ h p : ℝ, 0 < h → ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (B : S → ℝ → ℝ), LineBrownian Q 2 B →
    Integrable (fun q : Ω × S => forward (k h q.1) (fun x => B q.2 x + p * x) 0) (P.prod Q) ∧
      ∫ q : Ω × S, forward (k h q.1) (fun x => B q.2 x + p * x) 0 ∂P.prod Q = h * p ^ 2 / 4

def LimitPair : Prop := OnLimits fun _ _ P k =>
  ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (B : S → ℝ → ℝ), LineBrownian Q 2 B → ReversiblePair P k Q B

/-! ### T9: the flat value -/

/-- The flat passage time converges to the flat value of the limit, along the same scales. -/
def LimitFlat : Prop :=
  ∀ (T Ω : Type) [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [IsProbabilityMeasure μ]
    (w : T → Weights) (φ : ℕ → ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ → Ω → ℝ → ℝ → ℝ), FairWeights μ w → GeoLimit μ w φ P k →
    TendstoInDistribution (fun m τ => flatScaled (scale (φ m)) (w τ)) atTop
      (fun ω => forward (k 1 ω) (fun _ => 0) 0) (fun _ => μ) P

/-- **The parts give `GeoEvolution`.** The attained maximum in the composition clause follows
from the two strips. -/
def GeoEvolutionFromParts : Prop :=
  LimitExists → LimitTranslation → LimitStrip → LimitComposition → LimitAgreement →
    LimitAgreementReverse → LimitDrift → LimitMean → LimitPair → LimitFlat → GeoEvolution

end Geo
end TetrominoDeposition.Goe
