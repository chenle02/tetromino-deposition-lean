/-
Le Chen. Definitions for the proof of `UniformChord` on the sticky clock: the margin of the
speed, the envelope constant and prescribed connections. Book, Chapter 14. No statement is
made here.
-/
module

public import TetrominoDeposition.Mix.ChordTarget
public import TetrominoDeposition.Cell.ScaleTrackingTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages Cell.Chord

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- E:power-margin at the endpoint a. The one number b bounds a from both sides and gives the
coefficient 1/b. The endpoint depends on the diagram, so constants may depend on b only. -/
def Margin (b a : ℝ) : Prop :=
  b⁻¹ ≤ a ∧ a ≤ b ∧ leftRate X.speed a < 1 ∧
    ∀ d ∈ Ioc (0:ℝ) 1, leftRate X.speed a + b⁻¹ * d ^ 2 ≤ leftRate X.speed (a + d)

/-- The constants K allowed in E:power-envelope: for every sticky duration at least one,
every slope inside (-a,a) and every output site. -/
def Usable (h : TailParameters) (a q : ℝ) : Set ℝ :=
  {k : ℝ | 1 ≤ k ∧ ∀ s : ℝ, 1 ≤ s → ∀ w : ℝ, |w| < a → ∀ y : ℤ,
    admits X.law (fun ω => X.score 0 s w y ω - s * X.speed w)
      { h with K := k } X.speed a w s q}

/-- No path from the site x at age t to the site y at age t + s has reward at least c. -/
def unjoined (t s : ℝ) (x y : ℤ) (c : ℝ) : Set S :=
  {ω | ¬ ∃ q : ℝ, X.HasScore t s 0 x y ω q ∧ c ≤ q}

/-- A maximizing path of duration d + T ending at zero can pass through x at age d, and its
last piece, of duration T, then has tilted score p. -/
def Split (u d T : ℝ) (x : ℤ) (p : ℝ) (ω : S) : Prop :=
  X.HasScore d T u x 0 ω p ∧ X.score 0 (d + T) u 0 ω = X.score 0 d u x ω + p

/-- D(t) = t g(u) - m_t(u). -/
def deficit (t u : ℝ) : ℝ := t * X.speed u - X.mean t u

end TetrominoDeposition.Mix
