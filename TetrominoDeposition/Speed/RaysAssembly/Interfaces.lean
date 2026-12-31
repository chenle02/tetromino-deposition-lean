/-
Le Chen. Affine rays, inputs A1–A4. Book, Chapter 14. Sticky time T and slope u mean physical
time T/α and slope u/d, d = √α.
-/
module

public import TetrominoDeposition.Speed.AffineTailsTarget
public import TetrominoDeposition.Speed.StationaryGradientsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

namespace Rays

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- No endpoint obstruction is assumed. Each conditional estimate applies
to the affine piece alone, with the indicated extra inputs. -/
structure Piece (l r u ν h : ℝ) : Prop where
  pos : 0 < h
  small : h ≤ X.d
  left : l ≤ u - h
  right : u + h ≤ r
  line : ∀ e ∈ Icc l r, X.speed e = X.speed u + ν * (e - u)

def offset (h θ : ℝ) : Prop := θ = 0 ∨ θ = h/4 ∨ θ = -(h/4)

def D (u T : ℝ) : ℝ :=
  horizonScale (affineMean X.law X.N X.B (u / X.d)) (T / (X.α : ℝ))

/-- The same backward route is used at every cut. At a jump the later
position is tested at the cut, and the earlier one by the left limit. -/
def inStrip (v ν T R loss : ℝ) (p : ℤ) (win : Bool) (ω : Ω) : Prop :=
  let n := X.N ω
  let b := marks (X.B ω)
  let t := X.physical T
  ∃ (cs : List ℤ) (x y q : ℤ),
    Route n b 0 y (Ioc 0 t) cs x q ∧
    (win = true → y = 0 ∧
      X.d * q - X.drift * T + v * ((x : ℝ) - y) = X.score 0 T v 0 ω) ∧
    -loss ≤ X.d * q - X.drift * T + v * ((x : ℝ) - y) - T * X.speed v ∧
    ∀ s ∈ Icc 0 T, ∀ (z : ℤ) (later earlier : List ℤ) (a b' : ℤ),
      Route n b (X.physical s) y (Ioc (X.physical s) t) later z b' →
      Route n b 0 z (Ioc 0 (X.physical s)) earlier x a →
      cs = later ++ earlier → q = a + b' →
      |(z : ℝ) - p - ν * (T - s)| ≤ R

/-- A1 supplies the hypotheses of AffineTimes in physical time, and
a single maximizing path in the strip at the three needed slopes. -/
def Paths (u ν h : ℝ) : Prop :=
  let m := affineMean X.law X.N X.B (u / X.d)
  (∀ s, 0 ≤ s → 0 ≤ m s) ∧ ContinuousOn m (Ici 0) ∧
  ¬ BddAbove (m '' Ici 0) ∧
  Tendsto (fun s => m s / s ^ ((3 : ℝ)/4)) atTop (𝓝 0) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ θ, offset h θ →
    ∃ E : Set Ω, MeasurableSet E ∧ 1/2 ≤ X.law.real E ∧
      ∀ᵐ ω ∂X.law, ω ∈ E → inStrip X (u+θ) ν T (C * D X u T) (C * D X u T) 0 true ω

/-- A2 uses a slope-removed initial profile, independent of the clocks. -/
def Law (e : ℝ) (μ : Measure (Profile ℝ)) : Prop :=
  SlopeLimit X e μ ∧ SlopeInvariant X e μ ∧ SpatialMean μ

def Y (e u ν T : ℝ) (z : Profile ℝ × Ω) : ℝ :=
  (evolveAt X e T z.1 z.2 0 - T * X.speed e - z.1 ⌊T * ν⌋) / D X u T

def box (ν A T d : ℝ) (x y : ℤ) : Prop :=
  |(y : ℝ)| ≤ A * d ∧ |(x : ℝ) - T * ν| ≤ A * d

def EndEstimate (e u ν : ℝ) (μ : Measure (Profile ℝ)) : Prop :=
  let P := μ.prod X.law
  (∀ᶠ T : ℝ in atTop, Integrable (Y X e u ν T) P ∧ (∫ z, Y X e u ν T z ∂P) = 0) ∧
  (∀ A : ℝ, 0 < A → ∃ R : ℝ → Profile ℝ × Ω → ℝ,
    Tendsto (fun T => ∫ z, |R T z| ∂P) atTop (𝓝 0) ∧
    ∀ᶠ T : ℝ in atTop, Integrable (R T) P ∧
      ∀ᵐ z ∂P, ∀ x y : ℤ, box ν A T (D X u T) x y →
        ∀ q, X.HasScore 0 T e x y z.2 q →
          (q - T * X.speed e) / D X u T ≤ Y X e u ν T z + R T z) ∧
  (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ T : ℝ in atTop,
    (∫ z, max (-Y X e u ν T z - M) 0 ∂P) ≤ ε)

/-- A3. The success probability and strip radius are fixed before the
number of independent translates. All endpoints fit one larger box. -/
def Translates (v u ν : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p R : ℝ, 0 < p ∧ 0 < R ∧
    ∀ m : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
      let d := D X u T
      ∃ (b : Fin m → ℤ) (E : Fin m → Set Ω),
        (∀ i, |(b i : ℝ)| + R * d ≤ A * d) ∧
        (∀ i j, i ≠ j → 2 * R * d + 2 < |(b i : ℝ) - b j|) ∧
        iIndepSet E X.law ∧ ∀ i, MeasurableSet (E i) ∧ p ≤ X.law.real (E i) ∧
          ∀ᵐ ω ∂X.law, ω ∈ E i → inStrip X v ν T (R*d) (ε*d) (b i) false ω

def mix (l r u ν θ T : ℝ) (z : (Profile ℝ × Profile ℝ) × Ω) : ℝ :=
  ((r - (u+θ))/(r-l)) * Y X l u ν T (z.1.1,z.2) +
    (((u+θ) - l)/(r-l)) * Y X r u ν T (z.1.2,z.2)

def Small (l r u ν h : ℝ) (μ₁ μ₂ : Measure (Profile ℝ)) : Prop :=
  let P := (μ₁.prod μ₂).prod X.law
  ∀ θ : ℝ, |θ| = h/4 →
    (∀ᶠ T : ℝ in atTop, Integrable (mix X l r u ν θ T) P) ∧
    Tendsto (fun T => ∫ z, |mix X l r u ν θ T z| ∂P) atTop (𝓝 0)

/-- A4. An integrable upper envelope suffices, including an empty box. -/
def Cost (u ν h : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ R : ℝ → Ω → ℝ,
    Tendsto (fun T => ∫ ω, |R T ω| ∂X.law) atTop (𝓝 0) ∧
    ∀ᶠ T : ℝ in atTop, Integrable (R T) X.law ∧
      ∀ᵐ ω ∂X.law, ∀ x y : ℤ, box ν A T (D X u T) x y →
        ∀ q, X.HasScore 0 T u x y ω q →
          q - T * X.speed u + h/4 * |(x : ℝ) - y - T * ν| ≤ D X u T * R T ω

/-- A4. Read the slabs backwards. Use measurable versions of their
normalized interval maxima. The bound is simultaneous in all centres. -/
def Slabs (u ν : ℝ) : Prop :=
  ∃ ρ c lam₀ K : ℝ, 0 < ρ ∧ 0 < c ∧ 0 < lam₀ ∧
    ∀ᶠ T : ℝ in atTop, D X u T = 1 + affineMean X.law X.N X.B (u/X.d) (T/(X.α : ℝ)) →
      ∀ k : ℕ, 1 ≤ k → ∃ B : Fin k → ℤ → Ω → ℝ,
        (∀ i j, Measurable (B i j)) ∧
        (∀ l : Fin k → ℤ, iIndepFun (fun i => B i (l i)) X.law) ∧
        (∀ i j, Integrable (fun ω => Real.exp (lam₀ * |B i j ω|)) X.law ∧
          (∫ ω, Real.exp (lam₀ * |B i j ω|) ∂X.law) ≤ K) ∧
        (∀ i j, Integrable (B i j) X.law ∧ (∫ ω, B i j ω ∂X.law) ≤ -c) ∧
        ∀ᵐ ω ∂X.law, ∀ (i : Fin k) (j x y : ℤ) (q : ℝ),
          |(y : ℝ) - i.val * T * ν - ρ * j * D X u T| ≤ ρ * D X u T →
          X.HasScore ((k - 1 - i.val : ℕ) * T) T u x y ω q →
          q - T * X.speed u ≤ D X u T * B i j ω

end Rays

open Rays

def AffinePaths.{v} : Prop :=
  AffineTails.{v} → ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω)
    (l r u ν h : ℝ), Piece X l r u ν h → Paths X u ν h

def AffineEnds.{v} : Prop :=
  AffineTails.{v} → ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω)
    (l r u ν h : ℝ), Piece X l r u ν h → Paths X u ν h →
    ∀ (e : ℝ), e = l ∨ e = r → ∀ μ, Law X e μ → EndEstimate X e u ν μ

def AffineCombination.{v} : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω)
    (l r u ν h : ℝ), Piece X l r u ν h → Paths X u ν h →
    (∀ θ : ℝ, |θ| = h/4 → Translates X (u+θ) u ν) ∧
    ∀ μ₁ μ₂, Law X l μ₁ → Law X r μ₂ →
      EndEstimate X l u ν μ₁ → EndEstimate X r u ν μ₂ → Small X l r u ν h μ₁ μ₂

def AffineCost.{v} : Prop :=
  AffineTails.{v} → ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω)
    (l r u ν h : ℝ), Piece X l r u ν h → Paths X u ν h →
    ∀ μ₁ μ₂, Law X l μ₁ → Law X r μ₂ →
      EndEstimate X l u ν μ₁ → EndEstimate X r u ν μ₂ → Small X l r u ν h μ₁ μ₂ →
      Cost X u ν h ∧ Slabs X u ν

end TetrominoDeposition.Speed
