/-
Le Chen. Statement only: L:mix-dual (the velocity cost φ), L:mix-ordinary
(E:mix-54, the supporting lines of φ and its linear continuation) and L:mix-a33 (E:mix-44 and
E:mix-45, the cost of a path against its displacements), with constants common to all
fractions 0 < α ≤ 1. Sticky units. Every probability is the law of the clocks of X. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PathMotionTarget
public import TetrominoDeposition.Mix.PowerRatioTarget
public import TetrominoDeposition.Shells.Dual.Lemmas

@[expose] public section
noncomputable section

open MeasureTheory Set Topology

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Shells.Dual (phi values)
open Shells.Variables (kappa)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- C(π) = t g - Q, the cost of a path of duration t with q launches. The S mean is removed. -/
def pathCost (t : ℝ) (q : ℤ) : ℝ := t * X.speed 0 - (X.d * q - X.drift * t)

/-- Φ(h,x), the largest value of p x - h K(p) over the slopes |p| ≤ lam. At h = 1 it is the
function φ_* of the book: φ up to the velocity where lam is a maximizing slope, then linear. -/
def costShape (lam h x : ℝ) : ℝ := sSup ((fun p => p * x - h * kappa X.speed p) '' Icc (-lam) lam)

/-- The event of E:mix-44 on (e, e + M r]. The path starts (backward) in one of the bins [c, c + A²]
with c in F. The sites p 0, ..., p M are its positions at the ages i r, on any layer. -/
def paysPieces (e r A K u : ℝ) (M : ℕ) (F : Finset ℝ) : Set S :=
  {ω | ∀ (cs : List ℤ) (x y q : ℤ), pathOn X e (M * r) ω cs x y q →
    (∃ c ∈ F, c ≤ y ∧ (y:ℝ) ≤ c + A ^ 2) →
    ∀ (b : ℕ → Bool) (p : ℕ → ℤ),
      (∀ i ≤ M, siteOn X e (M * r) ω cs x y q (i * r) (b i) (p i)) →
        (∑ i ∈ Finset.range M, |(p (i+1) : ℝ) - p i|) / (4 * A ^ 2) - K * (M + u) ≤
          pathCost X (M * r) q / A}

/-- The upper bound at the tilts |lam| ≤ P, for all paths of duration M r that start within
D M A² / 2 of z. The total displacement is kept, and for an integer M also the displacements on
the M pieces. -/
def paysTilted (e r A z D P K u M : ℝ) : Set S :=
  {ω | ∀ (cs : List ℤ) (x y q : ℤ), pathOn X e (M * r) ω cs x y q →
    |(y:ℝ) - z| ≤ D * M * A ^ 2 / 2 → ∀ lam : ℝ, |lam| ≤ P →
      lam * ((x:ℝ) - y) / A ^ 2 - pathCost X (M * r) q / A ≤
        K * (M + u) - |(x:ℝ) - y| / A ^ 2 ∧
      ∀ m : ℕ, M = m → ∀ (b : ℕ → Bool) (p : ℕ → ℤ),
        (∀ i ≤ m, siteOn X e (M * r) ω cs x y q (i * r) (b i) (p i)) →
          lam * ((x:ℝ) - y) / A ^ 2 - pathCost X (M * r) q / A ≤
            K * (M + u) - (∑ i ∈ Finset.range m, |(p (i+1) : ℝ) - p i|) / A ^ 2}

/-- The lower bound: from the one start y there is, for each tilt |lam| ≤ P, a path whose tilted
value is at least -K (M + u). One event serves all these tilts. -/
def reachesTilted (e r A P K u M : ℝ) (y : ℤ) : Set S :=
  {ω | ∀ lam : ℝ, |lam| ≤ P → ∃ (cs : List ℤ) (x q : ℤ), pathOn X e (M * r) ω cs x y q ∧
    -(K * (M + u)) ≤ lam * ((x:ℝ) - y) / A ^ 2 - pathCost X (M * r) q / A}

/-- The event of E:mix-45: every path of duration t that starts within A² / 2 of z and has a
velocity of at most v costs at least t φ / L, up to the error K u A. -/
def paysVelocity (e t A z v L K u : ℝ) : Set S :=
  {ω | ∀ (cs : List ℤ) (x y q : ℤ), pathOn X e t ω cs x y q → |(y:ℝ) - z| ≤ A ^ 2 / 2 →
    |(x:ℝ) - y| ≤ v * t →
      t * phi X.speed (((x:ℝ) - y) / t) / L - K * u * A ≤ pathCost X t q}

end OneDiagram

/-- **L:mix-dual.** Here r is an age, A its scale and A² / r its velocity. First φ is finite and of
the order A / r at that velocity, it has a maximizing slope there, and every such slope lies in
[0, C / A]. Then, up to that velocity, φ is finite and φ(j q), φ(l q) are compared with φ(q), for
j ≥ 1 and 0 < l ≤ 1. The last part is the bound of r K(p/A) / A for |p| ≤ P. -/
def UniformDualCost.{v} : Prop :=
  (∃ c C a h t₁ : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < a ∧ 0 < h ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A : ℝ), t₁ ≤ r → IsScale X r A →
      (c * (A / r) ≤ phi X.speed (A ^ 2 / r) ∧ phi X.speed (A ^ 2 / r) ≤ C * (A / r) ∧
        (∃ p, p * (A ^ 2 / r) - kappa X.speed p = phi X.speed (A ^ 2 / r)) ∧
        ∀ p, p * (A ^ 2 / r) - kappa X.speed p = phi X.speed (A ^ 2 / r) → 0 ≤ p ∧ p ≤ C / A) ∧
      (∀ q : ℝ, |q| ≤ A ^ 2 / r → BddAbove (values X.speed q)) ∧
      (∀ j q : ℝ, 1 ≤ j → 0 < q → j * q ≤ A ^ 2 / r →
        phi X.speed (j * q) ≤ C * j ^ h * phi X.speed q) ∧
      ∀ l q : ℝ, 0 < l → l ≤ 1 → 0 < q → q ≤ A ^ 2 / r →
        phi X.speed (l * q) ≤ C * l ^ (1 + a) * phi X.speed q) ∧
  ∀ P : ℝ, 0 ≤ P → ∃ I t₂ : ℝ, 1 ≤ I ∧ 1 ≤ t₂ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A p : ℝ), t₂ ≤ r → IsScale X r A →
      |p| ≤ P → r * kappa X.speed (p / A) / A ≤ I

/-- **L:mix-ordinary**, E:mix-54. The constant B₀ comes before the age r₀, where φ is cut: Q is the
velocity of r₀ and lam any maximizing slope there. The function Φ = `costShape X lam` is then
h φ(x/h) up to the velocity Q and linear beyond. A line that supports Φ(1,·) near a velocity w with
B₀ |w| < Q supports it everywhere, and it is at most half of Φ(1,·) from B₀ |w| on. The last part
compares Φ with the scale A of an age h whose velocity is small against Q. -/
def UniformSupportLines.{v} : Prop :=
  ∃ (B₀ C t₁ : ℝ) (m : ℕ), 2 ≤ B₀ ∧ 1 ≤ C ∧ 1 ≤ t₁ ∧ 1 ≤ m ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r₀ B lam : ℝ), t₁ ≤ r₀ → IsScale X r₀ B →
      let Q := B ^ 2 / r₀
      let Φ := costShape X lam
      lam * Q - kappa X.speed lam = phi X.speed Q →
        (0 < lam ∧ lam ≤ C / B) ∧
        (∀ h x : ℝ, 0 < h → |x| ≤ Q * h →
          BddAbove (values X.speed (x / h)) ∧ Φ h x = h * phi X.speed (x / h)) ∧
        (∀ x : ℝ, Q ≤ |x| → Φ 1 x = lam * |x| - kappa X.speed lam) ∧
        (∀ x : ℝ, Φ 0 x = lam * |x|) ∧
        (∀ h x : ℝ, 0 ≤ h → 0 ≤ Φ h x) ∧
        (∀ h t x : ℝ, 0 ≤ h → h ≤ t → Φ t x ≤ Φ h x) ∧
        (∀ h t x y : ℝ, 0 ≤ h → 0 ≤ t →
          |Φ h x - Φ t y| ≤ kappa X.speed lam * |h - t| + lam * |x - y|) ∧
        (∀ w : ℝ, B₀ * |w| < Q →
          (∃ p, ∀ w', Φ 1 w + p * (w' - w) ≤ Φ 1 w') ∧
          ∀ p, (∀ᶠ w' in 𝓝 w, Φ 1 w + p * (w' - w) ≤ Φ 1 w') → ∀ w',
            Φ 1 w + p * (w' - w) ≤ Φ 1 w' ∧
            (B₀ * |w| ≤ |w'| → Φ 1 w + p * (w' - w) ≤ Φ 1 w' / 2)) ∧
        ∀ h A : ℝ, t₁ ≤ h → IsScale X h A → B₀ * (A ^ 2 / h) < Q → ∀ x : ℝ,
          (A ^ 2 ≤ |x| → A * (|x| / A ^ 2) ≤ C * Φ h x) ∧
          (B₀ * (|x| / h) < Q → h * phi X.speed (x / h) ≤ C * A * (1 + |x| / A ^ 2) ^ m)

/-- **E:mix-44.** The path pays for all its displacements on the M pieces. The constant depends on
the density D of the bins only through 1 + log D, as in the book's C_D. -/
def UniformCostPieces.{v} : Prop :=
  ∃ C t₁ : ℝ, 1 ≤ C ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A D e u : ℝ) (M : ℕ) (F : Finset ℝ),
      t₁ ≤ r → IsScale X r A → 1 ≤ D → 0 ≤ e → 1 ≤ u → 1 ≤ M → (F.card : ℝ) ≤ D * M →
        X.law.real (paysPieces X e r A (C * (1 + Real.log D)) u M F)ᶜ ≤ Real.exp (-u)

/-- The two bounds of L:mix-a33 at a tilt. The number M of units of length r is real. The constants
and the first age depend on the radius P of the tilts. The upper bound depends on the length
D M A² of the interval of starts through 1 + log D. -/
def UniformCostTilted.{v} : Prop :=
  ∀ P : ℝ, 0 ≤ P → ∃ U V t₁ : ℝ, 1 ≤ U ∧ 1 ≤ V ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A e u M : ℝ),
      t₁ ≤ r → IsScale X r A → 0 ≤ e → 1 ≤ u → 1 ≤ M →
        (∀ D z : ℝ, 1 ≤ D →
          X.law.real (paysTilted X e r A z D P (U * (1 + Real.log D)) u M)ᶜ ≤ Real.exp (-u)) ∧
        ∀ y : ℤ, X.law.real (reachesTilted X e r A P V u M y)ᶜ ≤ Real.exp (-u)

/-- **E:mix-45.** The velocities are at most half of the velocity B² / s of an age s ≥ t₁, where φ
is finite. The book takes the first such age. -/
def UniformCostLower.{v} : Prop :=
  ∃ L K t₁ : ℝ, 1 ≤ L ∧ 1 ≤ K ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s B : ℝ), t₁ ≤ s → IsScale X s B →
      (∀ q : ℝ, |q| ≤ B ^ 2 / s → BddAbove (values X.speed q)) ∧
      ∀ t A e z u : ℝ, t₁ ≤ t → IsScale X t A → 0 ≤ e → 1 ≤ u →
        X.law.real (paysVelocity X e t A z (B ^ 2 / (2 * s)) L K u)ᶜ ≤ Real.exp (-u)

/-- L:mix-dual and L:mix-ordinary are deterministic: the scale and the ratios E:mix-43 suffice. -/
def DualCostSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformDualCost.{v} ∧ UniformSupportLines.{v}

/-- L:mix-a33, from the displacement (E:mix-10) and L:mix-dual. -/
def PathCostSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformDisplacement.{v} → UniformDualCost.{v} →
    UniformCostPieces.{v} ∧ UniformCostTilted.{v} ∧ UniformCostLower.{v}

end TetrominoDeposition.Mix
