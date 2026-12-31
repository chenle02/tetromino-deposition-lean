/-
Le Chen. Physical scales and ordinary displacement costs. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Bands

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

/-- v is the physical velocity function, including its value at zero. -/
def kappa (v : ℝ → ℝ) (p : ℝ) : ℝ := v p - v 0

structure Scales where
  B : ℝ → ℝ
  t₀ : ℝ
  a : ℝ
  b : ℝ
  R : ℝ

namespace Scales

variable (S : Scales)

def W (s : ℝ) : ℝ := width S.B s
def u (s : ℝ) : ℝ := S.W s / s
def errB (s : ℝ) : ℝ := S.B (max S.t₀ s)
def errW (s : ℝ) : ℝ := S.W (max S.t₀ s)

/-- The upper square-root ratio and the strictly smaller power bound
are both retained. The cutoff t₀ affects errors only. -/
structure Physical (v : ℝ → ℝ) : Prop where
  t₀_ge : 1 ≤ S.t₀
  a_pos : 0 < S.a
  ab : S.a < S.b
  b_lt : S.b < 1/2
  R_ge : 1 ≤ S.R
  pos : ∀ t, 0 < t → 0 < S.B t
  inverse : ∀ t, 0 < t → t * kappa v (1/S.B t) = S.B t
  mono : MonotoneOn S.B (Ioi 0)
  continuous : ContinuousOn S.B (Ioi 0)
  ratios : ∀ s t, S.t₀ ≤ s → s ≤ t →
    (t/s)^S.a / S.R ≤ S.B t / S.B s ∧
    S.B t / S.B s ≤ S.R * (t/s)^S.b ∧
    S.B t / S.B s ≤ Real.sqrt (t/s)

end Scales

/-- Φ(h,x) is the perspective of the dual with the linear continuation, given by the truncated
supremum. -/
structure Shape where
  q : ℝ
  slope : ℝ
  Φ : ℝ → ℝ → ℝ
  δ : ℝ
  C : ℝ
  m : ℕ

/-- Line inputs. Only the costs inside the small cone are used in
an upper bound. The lower bound has no restriction on x. -/
structure Shape.Valid (F : Shape) (S : Scales) (v : ℝ → ℝ) (B₀ : ℝ) : Prop where
  q_pos : 0 < F.q
  slope_pos : 0 < F.slope
  δ_pos : 0 < F.δ
  small : B₀ * F.δ < F.q
  C_ge : 1 ≤ F.C
  m_ge : 1 ≤ F.m
  dual : ∀ h x, 0 ≤ h →
    IsLUB ((fun p => p*x - h*kappa v p) '' Icc (-F.slope) F.slope) (F.Φ h x)
  cone : ∀ h x, 0 < h → |x| ≤ F.q*h →
    IsLUB (Set.range fun p => p*x - h*kappa v p) (F.Φ h x)
  at_zero : ∀ x, F.Φ 0 x = F.slope * |x|
  nonneg : ∀ h x, 0 ≤ h → 0 ≤ F.Φ h x
  decreasing : ∀ h t x, 0 ≤ h → h ≤ t → F.Φ t x ≤ F.Φ h x
  lipschitz : ∀ h t x y, 0 ≤ h → 0 ≤ t →
    |F.Φ h x - F.Φ t y| ≤ F.C * (|h-t| + |x-y|)
  support : ∀ w, |w| ≤ F.δ → ∃ m : ℝ, ∀ w',
    F.Φ 1 w + m * (w' - w) ≤ F.Φ 1 w' ∧
    (B₀ * |w| ≤ |w'| → F.Φ 1 w + m * (w' - w) ≤ F.Φ 1 w' / 2)
  linear : ∀ᶠ t : ℝ in atTop, ∀ x, S.W t ≤ |x| →
    S.B t * (|x| / S.W t) / F.C ≤ F.Φ t x
  polynomial : ∀ᶠ t : ℝ in atTop, ∀ x, |x| ≤ F.q * t →
    F.Φ t x ≤ F.C * S.B t * (1 + |x| / S.W t)^F.m

end TetrominoDeposition.Shells.Variables
